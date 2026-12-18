// Dual-Mode Multiplayer Manager for Mega Tycoon 3D
// Layer 1: Instant Same-PC BroadcastChannel + Local/LAN Server Relay (/api/mp/sync)
// Layer 2: Online Internet P2P via PeerJS (WebRTC) when online/hosted
(function () {
  function randomRoomCode() {
    const chars = 'ABCDEFGHJKLMNPQRSTUVWXYZ23456789';
    let out = '';
    for (let i = 0; i < 4; i++) out += chars[Math.floor(Math.random() * chars.length)];
    return out;
  }

  function randomPeerId() {
    return 'p_' + Math.random().toString(36).slice(2, 10);
  }

  class MultiplayerManager {
    constructor(callbacks) {
      this.cb = callbacks || {};
      this.myId = randomPeerId();
      this.playerName = localStorage.getItem('mt3d_player_name') || 'Enrico';
      this.roomCode = null;
      this.isHost = false;
      this.connected = false;
      this.transportMode = 'offline'; // 'local' | 'lan' | 'p2p'

      // Remote peers map: id -> { id, name, x, y, z, yaw, avatarId, onGround, walkPhase, armSwing, fireAnim, speedCoil, gravityCoil, blaster, rebirths, targetX, targetY, targetZ, targetYaw, lastSeen, chatBubble, chatUntil }
      this.peers = new Map();

      // Local BroadcastChannel (instant same-PC multi-tab sync)
      this.bc = null;
      // HTTP LAN Relay state
      this.relayAvailable = false;
      this.lastEventSeq = 0;
      this.outboxEvents = [];
      this.seenEventIds = new Set();

      // WebRTC PeerJS state (for friends over the internet!)
      this.peer = null;
      this.peerConns = new Map();
      this.peerJsLoaded = false;

      this.syncTimer = 0;
      this.relayInFlight = false;

      this._tryLoadPeerJS();
    }

    setPlayerName(name) {
      const clean = (name || '').trim().slice(0, 16) || 'Jogador';
      this.playerName = clean;
      try { localStorage.setItem('mt3d_player_name', clean); } catch (e) {}
    }

    _tryLoadPeerJS() {
      if (window.Peer) {
        this.peerJsLoaded = true;
        return;
      }
      // Non-blocking optional PeerJS loader for internet P2P play
      if (location.protocol === 'http:' || location.protocol === 'https:') {
        const sc = document.createElement('script');
        sc.src = 'https://unpkg.com/peerjs@1.5.4/dist/peerjs.min.js';
        sc.async = true;
        sc.onload = () => {
          this.peerJsLoaded = !!window.Peer;
          if (this.connected && this.roomCode && !this.peer) {
            this._connectPeerJS(this.roomCode, this.isHost);
          }
        };
        sc.onerror = () => { this.peerJsLoaded = false; };
        document.head.appendChild(sc);
      }
    }

    createRoom(customCode) {
      const code = ((customCode || '').toUpperCase().replace(/[^A-Z0-9]/g, '').slice(0, 6)) || randomRoomCode();
      this.joinRoom(code, true);
      return code;
    }

    joinRoom(code, asHost = false) {
      const clean = (code || '').toUpperCase().replace(/[^A-Z0-9]/g, '').slice(0, 6);
      if (!clean) return false;

      this.leaveRoom(true);
      this.roomCode = clean;
      this.isHost = asHost;
      this.connected = true;
      this.transportMode = 'local';
      this.lastEventSeq = 0;
      this.peers.clear();

      // 1. Same-PC BroadcastChannel
      if (typeof BroadcastChannel !== 'undefined') {
        this.bc = new BroadcastChannel('mt3d_room_' + clean);
        this.bc.onmessage = (ev) => this._handleMessage(ev.data);
      }

      // 2. PeerJS WebRTC P2P (if available / online)
      if (window.Peer) {
        this._connectPeerJS(clean, asHost);
      }

      // Announce arrival
      this.sendEvent('join', { name: this.playerName });
      if (this.cb.onStatusChange) this.cb.onStatusChange();
      return true;
    }

    leaveRoom(silent = false) {
      if (this.connected && !silent) {
        this.sendEvent('leave', { name: this.playerName });
      }
      if (this.bc) {
        try { this.bc.close(); } catch (e) {}
        this.bc = null;
      }
      if (this.peer) {
        try { this.peer.destroy(); } catch (e) {}
        this.peer = null;
      }
      this.peerConns.clear();
      this.peers.clear();
      this.roomCode = null;
      this.connected = false;
      this.isHost = false;
      this.transportMode = 'offline';
      this.outboxEvents = [];
      if (!silent && this.cb.onStatusChange) this.cb.onStatusChange();
    }

    _connectPeerJS(code, asHost) {
      if (!window.Peer) return;
      try {
        const hostPeerId = 'megatycoon3d-enrico-' + code;
        const peer = asHost ? new window.Peer(hostPeerId) : new window.Peer();
        this.peer = peer;

        peer.on('open', () => {
          this.transportMode = 'p2p';
          if (!asHost) {
            const conn = peer.connect(hostPeerId, { reliable: false });
            this._setupPeerConn(conn);
          }
          if (this.cb.onStatusChange) this.cb.onStatusChange();
        });

        peer.on('connection', (conn) => {
          this._setupPeerConn(conn);
        });

        peer.on('error', () => {
          // Silently continue using Local/LAN/BroadcastChannel relay
        });
      } catch (e) {
        // Fallback smoothly to Local/LAN relay
      }
    }

    _setupPeerConn(conn) {
      if (!conn) return;
      conn.on('open', () => {
        this.peerConns.set(conn.peer, conn);
        this.transportMode = 'p2p';
        if (this.cb.onStatusChange) this.cb.onStatusChange();
      });
      conn.on('data', (data) => {
        this._handleMessage(data);
        // Host relays incoming messages to all other WebRTC clients in room
        if (this.isHost && data && data.senderId) {
          for (const [pid, c] of this.peerConns.entries()) {
            if (pid !== conn.peer && c.open) {
              try { c.send(data); } catch (e) {}
            }
          }
        }
      });
      conn.on('close', () => {
        this.peerConns.delete(conn.peer);
      });
    }

    sendEvent(type, payload) {
      if (!this.connected) return;
      const evt = {
        kind: 'event',
        id: this.myId + '_' + Date.now() + '_' + Math.random().toString(36).slice(2, 6),
        senderId: this.myId,
        senderName: this.playerName,
        type,
        payload: payload || {}
      };
      this.seenEventIds.add(evt.id);
      if (this.seenEventIds.size > 200) {
        const first = this.seenEventIds.values().next().value;
        this.seenEventIds.delete(first);
      }

      // Broadcast via BroadcastChannel
      if (this.bc) {
        try { this.bc.postMessage(evt); } catch (e) {}
      }
      // Broadcast via PeerJS
      for (const c of this.peerConns.values()) {
        if (c.open) {
          try { c.send(evt); } catch (e) {}
        }
      }
      // Queue for HTTP LAN relay
      this.outboxEvents.push(evt);
    }

    sendChat(text) {
      const clean = (text || '').trim().slice(0, 90);
      if (!clean || !this.connected) return;
      this.sendEvent('chat', { text: clean });
      if (this.cb.onChat) this.cb.onChat(this.playerName, clean, true);
    }

    _handleMessage(msg) {
      if (!msg || msg.senderId === this.myId) return;
      const now = performance.now();

      if (msg.kind === 'state') {
        this._upsertPeer(msg.senderId, msg.state, now);
      } else if (msg.kind === 'event') {
        if (this.seenEventIds.has(msg.id)) return;
        this.seenEventIds.add(msg.id);
        this._dispatchEvent(msg, now);
      }
    }

    _upsertPeer(id, st, now) {
      if (!id || id === this.myId || !st) return;
      let p = this.peers.get(id);
      const isNew = !p;
      if (!p) {
        p = {
          id,
          name: st.name || 'Amigo',
          x: st.x || 0, y: st.y || 0.25, z: st.z || 15,
          yaw: st.yaw || Math.PI,
          targetX: st.x || 0, targetY: st.y || 0.25, targetZ: st.z || 15,
          targetYaw: st.yaw || Math.PI,
          avatarId: st.avatarId || 'knight',
          weaponId: st.weaponId || 'default',
          pets: Array.isArray(st.pets) ? st.pets : [],
          onGround: true,
          walkPhase: 0,
          armSwing: 0,
          fireAnim: 0,
          speedCoil: false,
          gravityCoil: false,
          blaster: false,
          rebirths: 0,
          chatBubble: '',
          chatUntil: 0,
          lastSeen: now
        };
        this.peers.set(id, p);
      }
      p.name = st.name || p.name;
      p.targetX = st.x;
      p.targetY = st.y;
      p.targetZ = st.z;
      p.targetYaw = st.yaw;
      p.avatarId = st.avatarId || p.avatarId;
      p.weaponId = st.weaponId || p.weaponId || 'default';
      p.pets = Array.isArray(st.pets) ? st.pets : [];
      p.onGround = !!st.onGround;
      p.walkPhase = st.walkPhase || 0;
      p.armSwing = st.armSwing || 0;
      p.fireAnim = st.fireAnim || 0;
      p.speedCoil = !!st.speedCoil;
      p.gravityCoil = !!st.gravityCoil;
      p.blaster = !!st.blaster;
      p.rebirths = st.rebirths || 0;
      p.lastSeen = now;

      if (isNew && this.cb.onStatusChange) this.cb.onStatusChange();
    }

    _dispatchEvent(evt, now) {
      const { type, senderId, senderName, payload } = evt;
      if (type === 'leave') {
        this.peers.delete(senderId);
        if (this.cb.onChat) this.cb.onChat('Sistema', `${senderName} saiu da sala.`, false, true);
        if (this.cb.onStatusChange) this.cb.onStatusChange();
        return;
      }
      if (type === 'join') {
        if (this.cb.onChat) this.cb.onChat('Sistema', `${senderName} entrou na sala! 🎉`, false, true);
        if (this.cb.onStatusChange) this.cb.onStatusChange();
        return;
      }
      if (type === 'chat' && payload && payload.text) {
        const peer = this.peers.get(senderId);
        if (peer) {
          peer.chatBubble = payload.text;
          peer.chatUntil = now + 4500;
        }
        if (this.cb.onChat) this.cb.onChat(senderName, payload.text, false);
        return;
      }
      if (this.cb.onRemoteEvent) {
        this.cb.onRemoteEvent(type, payload, senderName, senderId);
      }
    }

    update(dt, localState) {
      const now = performance.now();

      // Smoothly interpolate all remote players at 60 FPS!
      const lerp = 1 - Math.exp(-14 * dt);
      for (const [id, p] of this.peers.entries()) {
        if (now - p.lastSeen > 8500) {
          this.peers.delete(id);
          if (this.cb.onStatusChange) this.cb.onStatusChange();
          continue;
        }
        p.x += (p.targetX - p.x) * lerp;
        p.y += (p.targetY - p.y) * lerp;
        p.z += (p.targetZ - p.z) * lerp;
        let dy = p.targetYaw - p.yaw;
        while (dy > Math.PI) dy -= Math.PI * 2;
        while (dy < -Math.PI) dy += Math.PI * 2;
        p.yaw += dy * lerp;
        if (p.chatBubble && now > p.chatUntil) p.chatBubble = '';
      }

      if (!this.connected) return;

      // Broadcast local player transform at ~14 Hz
      this.syncTimer += dt;
      if (this.syncTimer >= 0.072) {
        this.syncTimer = 0;
        const packet = {
          kind: 'state',
          senderId: this.myId,
          state: {
            name: this.playerName,
            ...localState
          }
        };
        if (this.bc) {
          try { this.bc.postMessage(packet); } catch (e) {}
        }
        for (const c of this.peerConns.values()) {
          if (c.open) {
            try { c.send(packet); } catch (e) {}
          }
        }
        this._pollHttpRelay(packet.state);
      }
    }

    _pollHttpRelay(state) {
      if (this.relayInFlight || location.protocol === 'file:') return;
      this.relayInFlight = true;
      const eventsToSend = this.outboxEvents.splice(0, 12);

      fetch('/api/mp/sync', {
        method: 'POST',
        headers: { 'Content-Type': 'application/json' },
        body: JSON.stringify({
          room: this.roomCode,
          id: this.myId,
          state,
          events: eventsToSend,
          sinceSeq: this.lastEventSeq
        })
      })
        .then((r) => (r.ok ? r.json() : null))
        .then((data) => {
          if (!data) return;
          this.relayAvailable = true;
          if (this.transportMode === 'local') {
            this.transportMode = 'lan';
            if (this.cb.onStatusChange) this.cb.onStatusChange();
          }
          const now = performance.now();
          if (data.peers) {
            for (const [pid, pst] of Object.entries(data.peers)) {
              this._upsertPeer(pid, pst, now);
            }
          }
          if (Array.isArray(data.events)) {
            for (const item of data.events) {
              if (item.seq > this.lastEventSeq) this.lastEventSeq = item.seq;
              if (item.evt) this._handleMessage(item.evt);
            }
          }
        })
        .catch(() => {
          // Static hosting without /api/mp/sync — BroadcastChannel + PeerJS WebRTC handle it!
        })
        .finally(() => {
          this.relayInFlight = false;
        });
    }

    getPlayerCount() {
      return this.connected ? (1 + this.peers.size) : 1;
    }

    getShareUrl() {
      if (!this.roomCode) return location.href;
      const u = new URL(location.href);
      u.searchParams.set('sala', this.roomCode);
      return u.toString();
    }
  }

  window.MultiplayerManager = MultiplayerManager;
})();
