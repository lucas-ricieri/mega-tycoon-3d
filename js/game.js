// Mega Tycoon 3D — Complete Roblox-Style 3D Tycoon Game Logic & Renderer
(function () {
  const MAT = window.MAT;
  const SFX = window.SoundFX;
  const SAVE_KEY = 'mega_tycoon_enrico_v1';

  // --- Formatting Helpers ---
  function formatMoney(n) {
    n = Math.floor(n);
    if (n >= 1000000000000) return '$' + (n / 1000000000000).toFixed(2).replace('.', ',') + 'T';
    if (n >= 1000000000) return '$' + (n / 1000000000).toFixed(2).replace('.', ',') + 'B';
    if (n >= 1000000) return '$' + (n / 1000000).toFixed(2).replace('.', ',') + 'M';
    if (n >= 10000) return '$' + (n / 1000).toFixed(1).replace('.', ',') + 'K';
    return '$' + n.toLocaleString('pt-BR');
  }

  function easeOutBack(t) {
    const c1 = 1.70158;
    const c3 = c1 + 1;
    const x = Math.min(1, Math.max(0, t));
    return Math.max(0.05, 1 + c3 * Math.pow(x - 1, 3) + c1 * Math.pow(x - 1, 2));
  }

  function clamp(v, lo, hi) {
    return v < lo ? lo : v > hi ? hi : v;
  }

  // --- Main Game Class ---
  class MegaTycoonGame {
    constructor() {
      this.canvas = document.getElementById('gameCanvas');
      this.overlay = document.getElementById('worldOverlay');
      this.engine = new window.Engine3D(this.canvas);

      // Persistent State
      this.state = {
        cash: 0,
        pendingCash: 0,
        unlocked: {},
        unlockedSkins: {},
        unlockedWeapons: { default: true },
        equippedWeapon: 'default',
        ownedPets: { tony_dog: 1 },
        equippedPets: [],
        eggsHatched: 0,
        bossKills: 0,
        secretBossKills: 0,
        bestObbyTime: null,
        rebirths: 0,
        wave: 1,
        bossLevel: 1,
        avatarId: 'knight',
        speedCoilOn: false,
        gravityCoilOn: false,
        blasterOn: false
      };

      // Player Physics State
      this.player = {
        x: 0, y: 0.25, z: 14.8,
        vx: 0, vy: 0, vz: 0,
        yaw: Math.PI, // Facing -Z (toward base)
        onGround: true,
        coyote: 0,
        jumpsLeft: 1,
        walkPhase: 0,
        armSwing: 0,
        fireCooldown: 0,
        fireAnim: 0
      };

      // Camera State
      this.cam = {
        yaw: 0.16,       // Slight 3/4 view showing Base, Purple Knight Castle, and Mini-Obby!
        pitch: 0.36,
        dist: 17.0,
        targetX: 0,
        targetY: 2.8,
        targetZ: 14.8
      };

      // Runtime Entities
      this.buildAnim = {};
      this.dropperTimers = {};
      this.cubes = [];
      this.particles = [];
      this.lasers = [];
      this.enemies = [];
      this.shockwaves = [];
      this.meteors = [];
      this.turretStun = 0;
      this.screenShake = 0;
      this.clouds = [];
      this.trees = [];
      this.obbies = [];
      this.colliders = [];

      // Wave State
      this.waveActive = false;
      this.waveToSpawn = 0;
      this.waveSpawnTimer = 0;

      // Turret Angles & Timers
      this.turrets = {
        left:  { yaw: 0, cd: 0 },
        right: { yaw: 0, cd: 0 },
        super: { yaw: 0, cd: 0 },
        knight: { yaw: 0, cd: 0, swing: 0 }
      };

      // Pet Robot State
      this.pet = { x: 4, y: 3, z: 16, bob: 0 };

      // Timers
      this.time = 0;
      this.autoCollectTimer = 0;
      this.passiveRentTimer = 0;
      this.fireworkTimer = 0;
      this.saveTimer = 0;
      this.padCooldown = 0;
      this.morphCooldown = 0;
      this.caveChestCooldown = 0;
      this.caveAltarCooldown = 0;
      this.secretPortalCooldown = 0;
      this.eggStationCooldown = 0;
      this.towerElevCd = 0;
      this.inTowerElev = false;
      this.petFollowers = [];

      // Mini-Obby Speedrun Timer & Clock state
      this.obbyRun = {
        active: false,
        elapsed: 0,
        finishFlash: 0
      };

      // Input State
      this.keys = {};
      this.joyVec = { x: 0, y: 0 };
      this.mouseDrag = { active: false, moved: false, lastX: 0, lastY: 0, btn: 0 };

      // DOM Label Pool
      this.labelNodes = new Map();

      this._initEnvironment();
      this._loadState();
      this._rebuildColliders();
      this._initMultiplayer();
      this._initUI();
      this._initInput();
      this._updateHUD();
      this._checkUrlRoomJoin();

      this.lastFrame = performance.now();
      requestAnimationFrame((t) => this._loop(t));
    }

    // --- Multiplier & Income Calculation ---
    getGlobalMultiplier() {
      const rebirthMult = 1 + this.state.rebirths;
      const petRoboMult = this.state.unlocked.pet_robo ? 1.3 : 1.0;
      const skinMult = this.getAvatarPreset().cashBonus || 1.0;
      const teamMult = (this.mp && this.mp.connected && this.mp.peers.size > 0) ? 1.2 : 1.0;
      let squadCashBonus = 1.0;
      for (const pid of (this.state.equippedPets || [])) {
        const pt = window.PET_CATALOG.find((x) => x.id === pid);
        if (pt) squadCashBonus += pt.cashAdd;
      }
      return rebirthMult * petRoboMult * skinMult * teamMult * squadCashBonus;
    }

    getPetDamageMultiplier() {
      let bonus = 1.0;
      for (const pid of (this.state.equippedPets || [])) {
        const pt = window.PET_CATALOG.find((x) => x.id === pid);
        if (pt) bonus += pt.dmgAdd;
      }
      return bonus;
    }

    // --- Multiplayer Integration ---
    _initMultiplayer() {
      this.myChatBubble = '';
      this.myChatUntil = 0;
      this.mp = new window.MultiplayerManager({
        onStatusChange: () => {
          this._updateMultiplayerUI();
          this._updateHUD();
        },
        onChat: (sender, text, isSelf, isSys) => {
          this._appendChatLine(sender, text, isSys);
          if (isSelf) {
            this.myChatBubble = text;
            this.myChatUntil = performance.now() + 4500;
          } else if (!isSys) {
            SFX.playCoin();
          }
        },
        onRemoteEvent: (type, payload, senderName) => {
          if (type === 'attack' && payload) {
            this.lasers.push({
              x1: payload.x1, y1: payload.y1, z1: payload.z1,
              x2: payload.x2, y2: payload.y2, z2: payload.z2,
              color: payload.color || '#00f5ff',
              thickness: payload.thickness || 0.28,
              life: 0.16, maxLife: 0.16
            });
            SFX.playLaser(0.95);
            // Apply friend's co-op damage to Final Boss or nearest enemy!
            if (payload.hitBoss) {
              const boss = this.getActiveFinalBoss();
              if (boss) this._damageEnemy(boss, payload.dmg || 35);
            } else if (payload.tx !== undefined) {
              let best = null, bd = 4.5;
              for (const en of this.enemies) {
                const d = Math.hypot(en.x - payload.tx, en.z - payload.tz);
                if (d < bd) { bd = d; best = en; }
              }
              if (best) this._damageEnemy(best, payload.dmg || 30);
            }
          } else if (type === 'spawn_boss') {
            if (!this.getActiveFinalBoss()) {
              const bType = (payload && payload.bossType) || 'shadow';
              this.spawnFinalBoss(bType, true);
              this.showToast(`💀 ${senderName} invocou um Chefe Supremo!`, 'gold');
            }
          } else if (type === 'start_wave') {
            if (!this.waveActive) {
              this.startWave(true);
              this.showToast(`🤖 ${senderName} iniciou a Onda ${this.state.wave}!`, 'gold');
            }
          } else if (type === 'skip_wave') {
            this.skipWave(true);
            this.showToast(`⏭️ ${senderName} pulou para a Onda ${this.state.wave}!`, 'gold');
          }
        }
      });
    }

    _checkUrlRoomJoin() {
      try {
        const params = new URLSearchParams(location.search);
        const code = params.get('sala');
        if (code && code.trim()) {
          this.mp.joinRoom(code.trim(), false);
          this.showToast(`🌐 Entrando na sala ${code.toUpperCase()}...`, 'gold');
          this._updateMultiplayerUI();
        }
      } catch (e) {}
    }

    _appendChatLine(sender, text, isSys = false) {
      const box = document.getElementById('mpChatMessages');
      if (!box) return;
      const line = document.createElement('div');
      line.className = 'chat-line' + (isSys ? ' sys' : '');
      if (isSys) {
        line.textContent = text;
      } else {
        const b = document.createElement('b');
        b.textContent = sender + ': ';
        line.appendChild(b);
        line.appendChild(document.createTextNode(text));
      }
      box.appendChild(line);
      while (box.children.length > 24) box.removeChild(box.firstChild);
      box.scrollTop = box.scrollHeight;
    }

    _updateMultiplayerUI() {
      const mp = this.mp;
      if (!mp) return;
      const count = mp.getPlayerCount();
      const btn = document.getElementById('mpBtn');
      const btnLabel = document.getElementById('mpBtnLabel');
      const chatBox = document.getElementById('mpChatBox');
      const teamTag = document.getElementById('mpTeamBonus');

      btn.classList.toggle('connected', mp.connected);
      btnLabel.textContent = mp.connected ? `Sala ${mp.roomCode} (${count})` : 'Multiplayer';
      chatBox.classList.toggle('hidden', !mp.connected);
      if (teamTag) teamTag.classList.toggle('hidden', !(mp.connected && mp.peers.size > 0));
      document.getElementById('mpChatTitle').textContent = mp.connected
        ? `💬 Sala ${mp.roomCode} (${count} online)`
        : '💬 Chat da Sala';

      const disc = document.getElementById('mpDisconnectedView');
      const conn = document.getElementById('mpConnectedView');
      disc.classList.toggle('hidden', mp.connected);
      conn.classList.toggle('hidden', !mp.connected);

      if (mp.connected) {
        document.getElementById('mpRoomCodeDisplay').textContent = mp.roomCode;
        document.getElementById('mpPlayerCount').textContent = String(count);
        const modeTxt = mp.transportMode === 'p2p'
          ? '🌐 Online P2P + Rede Local'
          : (mp.transportMode === 'lan' ? '📡 Rede Local / Servidor Ativo' : '⚡ Sala Local Ativa');
        document.getElementById('mpStatusText').textContent =
          count > 1
            ? `🟢 ${modeTxt} — ${count} jogadores juntos! (+20% dinheiro em equipe!)`
            : `🟢 ${modeTxt} — Envie o código ${mp.roomCode} para seus amigos entrarem!`;

        const list = document.getElementById('mpPlayerList');
        list.innerHTML = '';
        const addRow = (name, avatarId, isMe) => {
          const av = window.AVATAR_PRESETS.find((a) => a.id === avatarId) || window.AVATAR_PRESETS[0];
          const row = document.createElement('div');
          row.className = 'mp-player-row';
          row.innerHTML = `<span>${isMe ? '🟢 ' : '🔵 '}${name}${isMe ? ' (Você)' : ''}</span><span>${av.name}</span>`;
          list.appendChild(row);
        };
        addRow(mp.playerName, this.state.avatarId, true);
        for (const peer of mp.peers.values()) {
          addRow(peer.name, peer.avatarId, false);
        }
      }
    }

    isSkinUnlocked(preset) {
      if (!preset || !preset.tier || preset.tier === 'free') return true;
      return !!(this.state.unlockedSkins && this.state.unlockedSkins[preset.id]);
    }

    getEquippedWeapon() {
      const id = this.state.equippedWeapon || 'default';
      return window.RARE_WEAPONS.find((w) => w.id === id) || window.RARE_WEAPONS[0];
    }

    isWeaponUnlocked(weapon) {
      if (!weapon || weapon.id === 'default') return true;
      return !!(this.state.unlockedWeapons && this.state.unlockedWeapons[weapon.id]);
    }

    getEstimatedIncomePerSec() {
      const mult = this.getGlobalMultiplier();
      let perSec = 0;
      const f1Mult = (this.state.unlocked.upgrader_1 ? 2 : 1) * (this.state.unlocked.upgrader_2 ? 3 : 1);
      const f2Mult = this.state.unlocked.floor2_upgrader ? 4 : 1;
      for (const d of window.DROPPERS) {
        if (!this.state.unlocked[d.itemId]) continue;
        const m = d.floor === 1 ? f1Mult : f2Mult;
        perSec += (d.value * m * mult) / d.interval;
      }
      for (const item of window.TYCOON_ITEMS) {
        if (item.passiveIncome && this.state.unlocked[item.id]) {
          perSec += item.passiveIncome * mult;
        }
      }
      return perSec;
    }

    getAvatarPreset() {
      return window.AVATAR_PRESETS.find((a) => a.id === this.state.avatarId) || window.AVATAR_PRESETS[0];
    }

    // --- Persistence ---
    _loadState() {
      try {
        const raw = localStorage.getItem(SAVE_KEY);
        if (raw) {
          const parsed = JSON.parse(raw);
          Object.assign(this.state, parsed);
          if (!this.state.unlockedSkins) this.state.unlockedSkins = {};
          if (!this.state.unlockedWeapons) this.state.unlockedWeapons = { default: true };
          this.state.unlockedWeapons.default = true;
          if (!this.state.equippedWeapon) this.state.equippedWeapon = 'default';
          if (!this.state.ownedPets) this.state.ownedPets = {};
          if (!this.state.ownedPets.tony_dog) this.state.ownedPets.tony_dog = 1;
          if (!Array.isArray(this.state.equippedPets)) this.state.equippedPets = [];
          if (!this.state.eggsHatched) this.state.eggsHatched = 0;
          if (!this.state.bossKills) this.state.bossKills = 0;
          if (!this.state.secretBossKills) this.state.secretBossKills = 0;
          for (const k of Object.keys(this.state.unlocked)) {
            this.buildAnim[k] = 1;
          }
        }
      } catch (e) {
        // Ignore storage errors
      }
    }

    _saveState() {
      try {
        localStorage.setItem(SAVE_KEY, JSON.stringify(this.state));
      } catch (e) {
        // Ignore storage errors
      }
    }

    // --- Static World Decorations & Mini-Obby ---
    _initEnvironment() {
      // Fluffy blocky Roblox clouds
      for (let i = 0; i < 16; i++) {
        this.clouds.push({
          x: (Math.random() - 0.5) * 140,
          y: 34 + Math.random() * 14,
          z: (Math.random() - 0.5) * 140,
          s: 0.9 + Math.random() * 1.1,
          speed: 0.7 + Math.random() * 0.8
        });
      }

      // Blocky Roblox trees landscaped neatly around the houses, Castle, Cave, and road
      const treeSpots = [
        [-58, 10], [-58, -6], [-48, -14], [-30, -16], [-18, -22], [0, -24], [18, -24],
        [-55, 36], [-37, 34], [-20, 34], [34, 28], [52, 36],
        [-30, 48], [-12, 48], [14, 48], [42, 48], [50, -2], [38, -16]
      ];
      for (const [tx, tz] of treeSpots) {
        this.trees.push({
          x: tx, z: tz,
          h: 3.4 + ((Math.abs(tx * 7 + tz * 3)) % 20) * 0.12
        });
      }

      // Mini-Obby collectibles
      this.obbies = window.OBBY_PLATFORMS.map((p, idx) => ({
        ...p,
        idx,
        collected: false,
        respawnTimer: 0
      }));
    }

    // --- Solid World Colliders ---
    _rebuildColliders() {
      const cols = [];
      const addBox = (cx, cy, cz, sx, sy, sz, isWall = false) => {
        cols.push({
          minX: cx - sx / 2, maxX: cx + sx / 2,
          minY: cy - sy / 2, maxY: cy + sy / 2,
          minZ: cz - sz / 2, maxZ: cz + sz / 2,
          isWall
        });
      };

      // Tycoon Foundation Baseplate (top at y = 0.25)
      addBox(0, 0.125, 0, 28.4, 0.25, 28.4, false);

      // Obby Platforms
      for (const p of this.obbies) {
        addBox(p.x, p.y - p.sy / 2, p.z, p.sx, p.sy, p.sz, false);
      }

      // Neighborhood Houses (solid walls with open walkable front doorways!)
      for (const h of window.NEIGHBORHOOD_HOUSES) {
        const hw = h.w / 2, hd = h.d / 2;
        const wallT = 0.65;
        const doorZ = h.z + h.doorDir * hd;
        const backZ = h.z - h.doorDir * hd;
        const doorHalf = 1.65;
        const sideFrontW = Math.max(0.5, hw - doorHalf);

        // Floor foundation
        addBox(h.x, 0.1, h.z, h.w, 0.2, h.d, false);
        // Back, Left, Right walls
        addBox(h.x, h.h / 2, backZ, h.w, h.h, wallT, true);
        addBox(h.x - hw, h.h / 2, h.z, wallT, h.h, h.d, true);
        addBox(h.x + hw, h.h / 2, h.z, wallT, h.h, h.d, true);
        // Front wall split around doorway
        addBox(h.x - doorHalf - sideFrontW / 2, h.h / 2, doorZ, sideFrontW, h.h, wallT, true);
        addBox(h.x + doorHalf + sideFrontW / 2, h.h / 2, doorZ, sideFrontW, h.h, wallT, true);
        // Roof ceiling slab (walkable if you jump onto roof!)
        addBox(h.x, h.h + 0.2, h.z, h.w + 0.8, 0.4, h.d + 0.8, false);
      }

      // Purple Knight Castle Colliders (centered at x = -30, z = 0, footprint 16x16, gate on +Z)
      addBox(-30, 0.15, 0, 16.4, 0.3, 16.4, false);
      addBox(-30, 4.2, -8, 16.0, 8.4, 0.9, true);     // Back wall
      addBox(-38, 4.2, 0, 0.9, 8.4, 16.0, true);      // Left wall
      addBox(-22, 4.2, 0, 0.9, 8.4, 16.0, true);      // Right wall
      addBox(-35.4, 4.2, 8, 5.2, 8.4, 0.9, true);     // Front-left wall (leaves 5.6-wide gate)
      addBox(-24.6, 4.2, 8, 5.2, 8.4, 0.9, true);     // Front-right wall
      addBox(-30, 8.4, 0, 16.2, 0.4, 16.2, false);    // Castle roof deck

      // Secret Rocky Cave Colliders (x = -48, z = 4, open wide cavern entrance facing +Z!)
      addBox(-48, 3.8, -2.5, 13.0, 7.6, 1.8, true);   // Back rock wall
      addBox(-54.2, 3.8, 3.5, 2.0, 7.6, 13.0, true);  // Left rock wall
      addBox(-41.8, 3.8, 3.5, 2.0, 7.6, 13.0, true);  // Right rock wall
      addBox(-52.4, 3.4, 9.6, 3.2, 6.8, 2.2, true);   // Front-left arch boulder (leaves 5.6-wide cave mouth)
      addBox(-43.6, 3.4, 9.6, 3.2, 6.8, 2.2, true);   // Front-right arch boulder

      // Ground Floor Walls
      if (this.state.unlocked.floor_walls_1) {
        // Front wall left & right (wide doorway x: -3.5 .. +3.5)
        addBox(-8.5, 3.75, 13.5, 10.2, 7.0, 0.8, true);
        addBox(8.5, 3.75, 13.5, 10.2, 7.0, 0.8, true);
        // Left, right, back walls
        addBox(-13.5, 3.75, 0, 0.8, 7.0, 27.6, true);
        addBox(13.5, 3.75, 0, 0.8, 7.0, 27.6, true);
        addBox(0, 3.75, -13.5, 27.6, 7.0, 0.8, true);
      }

      // 2nd Floor Deck + Stairs
      if (this.state.unlocked.second_floor) {
        // 14 smooth stair steps climbing z: -3.0 -> -11.0, y: 0.25 -> 7.25
        for (let i = 0; i < 14; i++) {
          const sy = 0.25 + (i + 1) * 0.5;
          const sz = -3.1 - i * 0.58;
          addBox(5.8, sy - 0.25, sz, 3.4, 0.5, 0.72, false);
        }
        // 2nd floor slabs (leaving cutout x: 0.6..7.8, z: -11.0..-3.0 for stairs & jump pad)
        addBox(-6.5, 7.05, 0, 14.2, 0.4, 27.6, false);      // Left slab (-13.6 .. 0.6)
        addBox(7.1, 7.05, -12.3, 13.0, 0.4, 2.6, false);   // Back landing (-13.6 .. -11.0)
        addBox(7.1, 7.05, 5.3, 13.0, 0.4, 16.6, false);    // Front-right (-3.0 .. 13.6)
        addBox(10.7, 7.05, -7.0, 5.8, 0.4, 8.0, false);    // Far-right corridor (7.8 .. 13.6)
      }

      // 2nd Floor Walls
      if (this.state.unlocked.floor2_walls) {
        addBox(-13.5, 10.75, 0, 0.7, 7.0, 27.6, true);
        addBox(13.5, 10.75, 0, 0.7, 7.0, 27.6, true);
        addBox(0, 10.75, -13.5, 27.6, 7.0, 0.7, true);
        // Low front glass balcony railing (keeps player safe while letting them see out)
        addBox(-8.5, 8.2, 13.5, 10.0, 1.9, 0.5, true);
        addBox(8.5, 8.2, 13.5, 10.0, 1.9, 0.5, true);
      }

      // Roof / Helipad Terrace (y = 14.25, opening x: 7.4..11.6, z: -11.4..-7.2 for Jump Pad 2)
      if (this.state.unlocked.roof_helipad) {
        addBox(-3.1, 14.05, 0, 21.0, 0.4, 27.6, false);      // Main left/center (-13.6 .. 7.4)
        addBox(10.5, 14.05, 3.2, 6.2, 0.4, 20.8, false);     // Front-right (-7.2 .. 13.6)
        addBox(10.5, 14.05, -12.5, 6.2, 0.4, 2.2, false);    // Back-right (-13.6 .. -11.4)
        addBox(12.6, 14.05, -9.3, 2.0, 0.4, 4.2, false);     // Far-right edge (11.6 .. 13.6)
      }

      // 🏙️ 7-Floor Skyscraper Tower (x: -7..7, z: -34..-22), floor k surface at y = 0.3 + (k-1)*6
      for (let k = 1; k <= 7; k++) {
        if (!this.state.unlocked['torre_andar_' + k]) break;
        const fy = this._towerFloorY(k);
        addBox(0, fy - 0.2, -28, 14.4, 0.4, 12.4, false);             // Floor slab
        addBox(0, fy + 2.8, -34, 14.4, 5.6, 0.6, true);               // Back wall
        addBox(-7, fy + 2.8, -28, 0.6, 5.6, 12.4, true);              // Left wall
        addBox(7, fy + 2.8, -28, 0.6, 5.6, 12.4, true);               // Right wall
        if (k > 1) addBox(0, fy + 0.6, -22, 14.4, 1.2, 0.4, true);    // Front safety railing
        else {
          addBox(-6.6, fy + 2.8, -22, 0.8, 5.6, 0.8, true);           // Front pillars (open entrance)
          addBox(6.6, fy + 2.8, -22, 0.8, 5.6, 0.8, true);
        }
        if (k === 7) addBox(0, this._towerFloorY(8) - 0.2, -28, 14.4, 0.4, 12.4, false); // Roof
      }

      this.colliders = cols;
    }

    _towerFloorY(k) {
      return 0.3 + (k - 1) * 6.0;
    }

    _towerFloorsBuilt() {
      let n = 0;
      for (let k = 1; k <= 7; k++) {
        if (this.state.unlocked['torre_andar_' + k]) n = k; else break;
      }
      return n;
    }

    // --- UI & Event Bindings ---
    _initUI() {
      const soundBtn = document.getElementById('soundBtn');
      soundBtn.addEventListener('click', () => {
        const muted = SFX.toggleMute();
        soundBtn.textContent = muted ? '🔇' : '🔊';
      });

      document.getElementById('waveBtn').addEventListener('click', () => this.startWave());
      document.getElementById('skipWaveBtn').addEventListener('click', () => this.skipWave());
      document.getElementById('bossBtn').addEventListener('click', () => {
        this._renderBossGrid();
        this._openModal('bossModal');
      });
      document.getElementById('weaponsBtn').addEventListener('click', () => {
        this._renderWeaponsGrid();
        this._openModal('weaponsModal');
      });
      document.getElementById('petsBtn').addEventListener('click', () => {
        this._renderPetsModal();
        this._openModal('petsModal');
      });
      document.getElementById('equipBestPetsBtn').addEventListener('click', () => this.equipBestPets());
      document.getElementById('mpBtn').addEventListener('click', () => {
        document.getElementById('mpNameInput').value = this.mp.playerName;
        this._updateMultiplayerUI();
        this._openModal('mpModal');
      });

      // Multiplayer Modal Controls
      const mpNameInput = document.getElementById('mpNameInput');
      mpNameInput.value = this.mp.playerName;
      mpNameInput.addEventListener('change', () => {
        this.mp.setPlayerName(mpNameInput.value);
        this._updateMultiplayerUI();
      });

      document.getElementById('mpCreateBtn').addEventListener('click', () => {
        this.mp.setPlayerName(mpNameInput.value);
        const code = this.mp.createRoom();
        SFX.playBuy();
        this._appendChatLine('Sistema', `Sala ${code} criada! Convide seus amigos!`, true);
        this.showToast(`🌐 Sala ${code} criada! Passe o código para seus amigos!`, 'gold');
        this._updateMultiplayerUI();
      });

      const doJoin = () => {
        const raw = document.getElementById('mpCodeInput').value.trim();
        if (!raw) {
          SFX.playError();
          this.showToast('Digite o código de 4 letras da sala!', 'warn');
          return;
        }
        this.mp.setPlayerName(mpNameInput.value);
        this.mp.joinRoom(raw, false);
        SFX.playBuy();
        this._appendChatLine('Sistema', `Você entrou na sala ${this.mp.roomCode}!`, true);
        this.showToast(`🤝 Entrou na sala ${this.mp.roomCode}!`, 'gold');
        this._updateMultiplayerUI();
      };
      document.getElementById('mpJoinBtn').addEventListener('click', doJoin);
      document.getElementById('mpCodeInput').addEventListener('keydown', (e) => {
        if (e.key === 'Enter') doJoin();
      });

      document.getElementById('mpCopyCodeBtn').addEventListener('click', () => {
        if (!this.mp.roomCode) return;
        navigator.clipboard?.writeText(this.mp.roomCode).catch(() => {});
        SFX.playCoin();
        this.showToast(`📋 Código ${this.mp.roomCode} copiado!`, 'gold');
      });

      document.getElementById('mpCopyLinkBtn').addEventListener('click', () => {
        const url = this.mp.getShareUrl();
        navigator.clipboard?.writeText(url).catch(() => {});
        SFX.playCoin();
        this.showToast('🔗 Link da sala copiado! Envie ou abra em outra aba!', 'gold');
      });

      document.getElementById('mpLeaveBtn').addEventListener('click', () => {
        this.mp.leaveRoom();
        SFX.playCoin();
        this.showToast('🚪 Você saiu da sala multiplayer.');
        this._updateMultiplayerUI();
      });

      // Live Chat Form & Quick Emotes
      document.getElementById('mpChatForm').addEventListener('submit', (e) => {
        e.preventDefault();
        const inp = document.getElementById('mpChatInput');
        if (inp.value.trim()) {
          this.mp.sendChat(inp.value.trim());
          inp.value = '';
        }
        inp.blur();
      });
      document.querySelectorAll('.emote-btn').forEach((btn) => {
        btn.addEventListener('click', () => {
          this.mp.sendChat(btn.dataset.emote);
        });
      });
      document.getElementById('avatarBtn').addEventListener('click', () => {
        this._renderAvatarGrid();
        this._openModal('avatarModal');
      });
      document.getElementById('helpBtn').addEventListener('click', () => this._openModal('helpModal'));
      document.getElementById('rebirthBtn').addEventListener('click', () => {
        document.getElementById('nextMultLabel').textContent = (this.state.rebirths + 2) + 'x';
        this._openModal('rebirthModal');
      });

      document.getElementById('confirmRebirthBtn').addEventListener('click', () => {
        this._closeModal('rebirthModal');
        this.performRebirth();
      });

      document.getElementById('resetBtn').addEventListener('click', () => {
        if (confirm('Tem certeza que quer reiniciar todo o seu Tycoon do zero?')) {
          localStorage.removeItem(SAVE_KEY);
          location.reload();
        }
      });

      document.querySelectorAll('[data-close]').forEach((btn) => {
        btn.addEventListener('click', () => this._closeModal(btn.getAttribute('data-close')));
      });

      // Hotbar Clicks
      document.getElementById('slotSpeed').addEventListener('click', () => this.toggleGear(1));
      document.getElementById('slotBlaster').addEventListener('click', () => this.toggleGear(2));
      document.getElementById('slotGravity').addEventListener('click', () => this.toggleGear(3));
      document.getElementById('slotHome').addEventListener('click', () => this.teleportHome());

      // Populate Avatar, Boss Arena, Rare Weapons & Pets Grids
      this._renderAvatarGrid();
      this._renderBossGrid();
      this._renderWeaponsGrid();
      this._renderPetsModal();

      // Touch Controls Detection
      if ('ontouchstart' in window || navigator.maxTouchPoints > 0) {
        document.getElementById('touchControls').classList.remove('hidden');
        this._initTouchControls();
      }
    }

    _openModal(id) {
      document.getElementById(id).classList.remove('hidden');
    }

    _closeModal(id) {
      document.getElementById(id).classList.add('hidden');
    }

    _renderAvatarGrid() {
      const grid = document.getElementById('avatarGrid');
      if (!grid) return;
      grid.innerHTML = '';

      for (const preset of window.AVATAR_PRESETS) {
        const unlocked = this.isSkinUnlocked(preset);
        const selected = preset.id === this.state.avatarId;
        const tierCls = preset.tier && preset.tier !== 'free' ? ' tier-' + preset.tier : '';

        const card = document.createElement('button');
        card.className = 'avatar-option' + tierCls + (selected ? ' selected' : '');
        card.dataset.id = preset.id;

        const badgeHtml = preset.tierLabel
          ? `<span class="skin-badge ${preset.tier}">${preset.tierLabel}</span>`
          : '';
        const perkHtml = preset.perkText
          ? `<span class="skin-perk">${preset.perkText}</span>`
          : '';

        let statusHtml = '';
        if (selected) {
          statusHtml = `<span class="skin-status owned">✅ EQUIPADA</span>`;
        } else if (unlocked) {
          statusHtml = preset.tier !== 'free'
            ? `<span class="skin-status owned">🔓 Desbloqueada</span>`
            : `<span class="skin-status">Grátis</span>`;
        } else if (preset.tier === 'boss_drop') {
          statusHtml = `<span class="skin-status locked-boss">🔒 2% Drop (Chefes: ${this.state.bossKills || 0})</span>`;
        } else if (preset.tier === 'secret_boss' || preset.tier === 'icon_boss' || preset.tier === 'goat_boss' || preset.tier === 'hyper_boss' || preset.tier === 'adm_boss' || preset.tier === 'cr7_boss' || preset.tier === 'legend_boss') {
          statusHtml = `<span class="skin-status locked-boss">🔒 ${preset.dropChance || 4}% Drop (Boss Secreto: ${this.state.secretBossKills || 0})</span>`;
        } else {
          statusHtml = `<span class="skin-status">🔒 Comprar ${formatMoney(preset.cost)}</span>`;
        }

        card.innerHTML = `
          ${badgeHtml}
          <div class="avatar-swatch">
            <div class="swatch-head" style="background:${preset.head}"></div>
            <div class="swatch-torso" style="background:${preset.torso}"></div>
            <div class="swatch-legs" style="background:${preset.legs}"></div>
          </div>
          <span>${preset.name}</span>
          ${perkHtml}
          ${statusHtml}
        `;

        card.addEventListener('click', () => this._onClickSkinCard(preset));
        grid.appendChild(card);
      }
    }

    _onClickSkinCard(preset) {
      if (this.isSkinUnlocked(preset)) {
        this.state.avatarId = preset.id;
        SFX.playCoin();
        this._spawnBurst(this.player.x, this.player.y + 2.0, this.player.z, preset.torso, 14);
        this._saveState();
        this._updateHUD();
        this._renderAvatarGrid();
        this.showToast(`🎨 Skin equipada: ${preset.name}!`);
        return;
      }

      if (preset.tier === 'boss_drop') {
        SFX.playBossSpawn();
        this.showToast('💀 Derrote o Chefe Final (Tecla B) para 2% de chance de dropar esta skin mítica!', 'warn');
        return;
      }
      if (preset.tier === 'secret_boss' || preset.tier === 'icon_boss' || preset.tier === 'goat_boss' || preset.tier === 'hyper_boss' || preset.tier === 'adm_boss' || preset.tier === 'cr7_boss' || preset.tier === 'legend_boss') {
        if (preset.tier === 'cr7_boss' || preset.tier === 'legend_boss') SFX.playSiuuu(); else if (preset.tier === 'goat_boss') SFX.playGoat(); else SFX.playBossSpawn();
        const bName = preset.tier === 'legend_boss' ? preset.name
          : (preset.id === 'secret_cr7_skin' ? '⚽ BOSS CRISTIANO RONALDO (CR7)'
          : (preset.id === 'secret_adm_skin' ? '🛡️ BOSS ADM SUPREMO'
          : (preset.id === 'secret_hyper_skin' ? '⚡ BOSS HIPER SUPREMO'
          : (preset.id === 'secret_goat_skin' ? '🐐 Boss Cabra (GOAT)'
          : (preset.id === 'secret_icon_skin' ? '💠 Soberano ICON'
          : (preset.id === 'secret_eclipse_skin' ? '☀️ Imperador Eclipse'
          : (preset.id === 'secret_dragon_skin' ? '⚡ Dragão Galáctico' : '👁️ Entidade do Vazio')))))));
        this.showToast(`🔥 Derrote ${bName} para ${preset.dropChance || 4}% de chance de dropar esta skin!`, 'warn');
        return;
      }

      // Buy VIP / VIP+ skin with Tycoon cash
      if (this.state.cash >= preset.cost) {
        this.state.cash -= preset.cost;
        this.state.unlockedSkins[preset.id] = true;
        this.state.avatarId = preset.id;
        SFX.playRebirth();
        this._spawnBurst(this.player.x, this.player.y + 2.2, this.player.z, '#ffd43b', 28);
        this._saveState();
        this._updateHUD();
        this._renderAvatarGrid();
        this.showToast(`🎉 Skin ${preset.tierLabel} desbloqueada: ${preset.name}!`, 'gold');
      } else {
        SFX.playError();
        this.showToast(`Falta ${formatMoney(preset.cost - this.state.cash)} para comprar ${preset.name}!`, 'warn');
      }
    }

    _renderBossGrid() {
      const grid = document.getElementById('bossGrid');
      if (!grid) return;
      grid.innerHTML = '';
      const lv = this.state.bossLevel || 1;
      const mult = this.getGlobalMultiplier();
      const active = this.getActiveFinalBoss();

      for (const b of window.BOSS_TYPES) {
        const hp = Math.round(b.baseHp * (1 + (lv - 1) * 0.55));
        const rew = Math.round(b.baseReward * lv * mult);
        const card = document.createElement('div');
        card.className = 'boss-pick-card boss-' + b.id;
        card.innerHTML = `
          <div class="boss-pick-icon">${b.icon}</div>
          <div class="boss-pick-name">${b.name}</div>
          <div class="boss-pick-stats">❤️ ${hp.toLocaleString('pt-BR')} HP • 🏆 +${formatMoney(rew)}</div>
          <div class="boss-pick-desc">${b.desc}</div>
          <div class="boss-pick-drops">${b.dropText}</div>
          <button class="boss-spawn-btn">${active ? '⚔️ Chefe em Batalha!' : '⚔️ INVOCAR (Nv. ' + lv + ')'}</button>
        `;
        card.querySelector('.boss-spawn-btn').addEventListener('click', () => {
          this._closeModal('bossModal');
          this.spawnFinalBoss(b.id, false);
        });
        grid.appendChild(card);
      }
    }

    _renderWeaponsGrid() {
      const grid = document.getElementById('weaponsGrid');
      if (!grid) return;
      grid.innerHTML = '';

      for (const w of window.RARE_WEAPONS) {
        const unlocked = this.isWeaponUnlocked(w);
        const equipped = (this.state.equippedWeapon || 'default') === w.id;
        const card = document.createElement('button');
        card.className = `weapon-card rar-${w.rarity}` + (equipped ? ' selected' : '');

        let statusHtml = '';
        if (equipped) {
          statusHtml = `<span class="skin-status owned">✅ EQUIPADA</span>`;
        } else if (unlocked) {
          statusHtml = `<span class="skin-status owned">🔓 Equipar</span>`;
        } else {
          statusHtml = `<span class="skin-status">🔒 Comprar ${formatMoney(w.cost)}</span>`;
        }

        const dropHtml = w.bossDropSource
          ? `<span class="weapon-drop-note">🎁 ou Drop: ${w.bossDropSource}</span>`
          : '';

        card.innerHTML = `
          <span class="weapon-badge">${w.rarityLabel}</span>
          <div class="weapon-icon">${w.icon}</div>
          <div class="weapon-name">${w.name}</div>
          <span class="skin-perk">${w.perkText}</span>
          ${dropHtml}
          ${statusHtml}
        `;
        card.addEventListener('click', () => this._onClickWeaponCard(w));
        grid.appendChild(card);
      }
    }

    _onClickWeaponCard(w) {
      if (this.isWeaponUnlocked(w)) {
        this.state.equippedWeapon = w.id;
        if (w.id !== 'default') this.state.blasterOn = true;
        SFX.playCoin();
        this._spawnBurst(this.player.x, this.player.y + 2.0, this.player.z, w.beamCol, 16);
        this._saveState();
        this._updateHUD();
        this._renderWeaponsGrid();
        this.showToast(`⚔️ Arma equipada: ${w.name}! (Aperte F ou Clique para atacar!)`, 'gold');
        return;
      }

      if (this.state.cash >= w.cost) {
        this.state.cash -= w.cost;
        this.state.unlockedWeapons[w.id] = true;
        this.state.equippedWeapon = w.id;
        this.state.blasterOn = true;
        SFX.playRebirth();
        this._spawnBurst(this.player.x, this.player.y + 2.2, this.player.z, w.beamCol, 28);
        this._saveState();
        this._updateHUD();
        this._renderWeaponsGrid();
        this.showToast(`🎉 Arma ${w.rarityLabel} comprada e equipada: ${w.name}!`, 'gold');
      } else {
        SFX.playError();
        this.showToast(`Falta ${formatMoney(w.cost - this.state.cash)} para comprar ${w.name}!`, 'warn');
      }
    }

    // --- Pets & Egg Hatcher Modal Logic ---
    _renderPetsModal() {
      const eggsGrid = document.getElementById('eggsGrid');
      const petsGrid = document.getElementById('petsGrid');
      if (!eggsGrid || !petsGrid) return;

      const MAX_PETS = 12;
      const eqList = this.state.equippedPets || [];
      const eqCount = eqList.length;
      const eqSpan = document.getElementById('petsEquipCount');
      if (eqSpan) eqSpan.textContent = `${eqCount}/${MAX_PETS} equipados`;

      const slotsBar = document.getElementById('petSlotsBar');
      if (slotsBar) {
        slotsBar.innerHTML = '';
        for (let i = 0; i < MAX_PETS; i++) {
          const pid = eqList[i];
          const pObj = pid ? window.PET_CATALOG.find((x) => x.id === pid) : null;
          const slot = document.createElement('button');
          slot.type = 'button';
          slot.className = 'pet-slot-pill' + (pObj ? ' filled' : '');
          if (pObj) {
            slot.title = `Clique para guardar ${pObj.name}`;
            slot.innerHTML = `<span class="pet-slot-icon">${pObj.icon}</span><span class="pet-slot-name">${pObj.name}</span>`;
            slot.addEventListener('click', () => this._toggleEquipPet(pObj));
          } else {
            slot.innerHTML = `<span class="pet-slot-icon">➕</span><span class="pet-slot-name">Espaço ${i + 1}</span>`;
          }
          slotsBar.appendChild(slot);
        }
      }

      eggsGrid.innerHTML = '';
      for (const egg of window.PET_EGGS) {
        const cls = egg.id === 'egg_rare' ? 'egg-rare'
          : (egg.id === 'egg_legend' ? 'egg-legend'
          : (egg.id === 'egg_impossible' ? 'egg-impossible'
          : (egg.id === 'egg_cr7' ? 'egg-cr7-tier'
          : (egg.id === 'egg_adm' ? 'egg-adm-tier'
          : (egg.id === 'egg_hyper' ? 'egg-hyper-tier'
          : (egg.id === 'egg_goat' ? 'egg-goat-tier'
          : (egg.id === 'egg_icon' ? 'egg-icon-tier' : 'egg-mythic')))))));
        const eggIcon = egg.id === 'egg_cr7' ? '⚽' : (egg.id === 'egg_adm' ? '🛡️' : (egg.id === 'egg_hyper' ? '⚡' : (egg.id === 'egg_goat' ? '🐐' : (egg.id === 'egg_icon' ? '💠' : (egg.id === 'egg_impossible' ? '🌌' : '🥚')))));
        const card = document.createElement('button');
        card.className = `egg-card ${cls}`;
        card.innerHTML = `
          <div class="egg-icon">${eggIcon}</div>
          <div class="egg-name">${egg.name}</div>
          <div class="egg-odds">${egg.oddsText}</div>
          <div class="egg-price">Chocar ${formatMoney(egg.cost)}</div>
        `;
        card.addEventListener('click', () => this.hatchEgg(egg));
        eggsGrid.appendChild(card);
      }

      petsGrid.innerHTML = '';
      for (const pet of window.PET_CATALOG) {
        const count = (this.state.ownedPets && this.state.ownedPets[pet.id]) || 0;
        const equippedIdx = (this.state.equippedPets || []).indexOf(pet.id);
        const equipped = equippedIdx >= 0;
        const card = document.createElement('button');
        card.className = `pet-card pet-${pet.rarity}` + (equipped ? ' selected' : '') + (count === 0 ? ' locked-pet' : '');
        const statusHtml = equipped
          ? `<span class="skin-status owned">✅ EQUIPADO</span>`
          : (count > 0 ? `<span class="skin-status owned">🔓 Equipar (x${count})</span>` : `<span class="skin-status">🔒 Choque Ovos!</span>`);

        card.innerHTML = `
          <span class="pet-badge">${pet.rarityLabel}</span>
          <div class="pet-icon">${pet.icon}</div>
          <div class="pet-name">${pet.name}</div>
          <span class="skin-perk">${pet.perkText}</span>
          ${statusHtml}
        `;
        card.addEventListener('click', () => this._toggleEquipPet(pet));
        petsGrid.appendChild(card);
      }
    }

    hatchEgg(egg) {
      if (this.state.cash < egg.cost) {
        SFX.playError();
        this.showToast(`Falta ${formatMoney(egg.cost - this.state.cash)} para abrir ${egg.name}!`, 'warn');
        return;
      }
      this.state.cash -= egg.cost;
      this.state.eggsHatched = (this.state.eggsHatched || 0) + 1;

      // Weighted RNG roll!
      const totalW = egg.table.reduce((acc, it) => acc + it.w, 0);
      let r = Math.random() * totalW;
      let pickedId = egg.table[0].petId;
      for (const it of egg.table) {
        r -= it.w;
        if (r <= 0) {
          pickedId = it.petId;
          break;
        }
      }

      const pet = window.PET_CATALOG.find((p) => p.id === pickedId) || window.PET_CATALOG[0];
      this.state.ownedPets[pet.id] = (this.state.ownedPets[pet.id] || 0) + 1;

      // Auto-equip if under 12 equipped and not already equipped!
      if (this.state.equippedPets.length < 12 && !this.state.equippedPets.includes(pet.id)) {
        this.state.equippedPets.push(pet.id);
      }

      const isCr7 = pet.rarity === 'cr7';
      const isAdm = pet.rarity === 'adm';
      const isHyper = pet.rarity === 'hiper';
      const isGoat = pet.rarity === 'goat';
      const isIcon = pet.rarity === 'icon';
      const isImpossible = pet.rarity === 'impossivel';
      const isHuge = isCr7 || isAdm || isHyper || isGoat || isIcon || isImpossible || pet.rarity === 'secreto' || pet.rarity === 'mitico' || pet.rarity === 'lendario';
      if (isCr7 || isAdm || isHyper || isGoat || isIcon || isImpossible) {
        if (isCr7) SFX.playSiuuu();
        if (isGoat) SFX.playGoat();
        SFX.playRebirth();
        this.screenShake = (isCr7 || isAdm || isHyper || isGoat || isIcon) ? 0.80 : 0.55;
        this._spawnFirework(this.player.x, this.player.y + 8, this.player.z);
        this._spawnFirework(this.player.x - 3.5, this.player.y + 10, this.player.z);
        this._spawnFirework(this.player.x + 3.5, this.player.y + 10, this.player.z);
        if (isCr7 || isAdm || isHyper || isGoat || isIcon) {
          this._spawnFirework(this.player.x, this.player.y + 12, this.player.z - 2);
          this._spawnFirework(this.player.x, this.player.y + 12, this.player.z + 2);
        }
      } else if (isHuge) {
        SFX.playRebirth();
        this._spawnFirework(this.player.x, this.player.y + 8, this.player.z);
      } else {
        SFX.playBuy();
      }
      this._spawnBurst(this.player.x, this.player.y + 2.4, this.player.z, pet.accentCol, (isCr7 || isAdm || isHyper || isGoat || isIcon) ? 68 : (isImpossible ? 45 : (isHuge ? 32 : 16)));

      const banner = document.getElementById('petHatchBanner');
      if (banner) {
        banner.classList.remove('hidden');
        banner.innerHTML = isCr7
          ? `⚽👑 SIIIUUU!! VOCÊ TIROU A LENDA CR7: <b>${pet.name}</b> (${pet.perkText})!`
          : (isAdm
            ? `🛡️👑 PODER ADM!! VOCÊ TIROU UM PET ADM: <b>${pet.name}</b> (${pet.perkText})!`
            : (isHyper
              ? `⚡🔥 OVERDRIVE HIPER!! VOCÊ TIROU UM PET HIPER: <b>${pet.name}</b> (${pet.perkText})!`
              : (isGoat
                ? `🐐🔥 PET GOAT SUPREMO!! VOCÊ TIROU: <b>${pet.name}</b> (${pet.perkText})!`
                : (isIcon
                  ? `💠✨ RARIDADE ICON!! VOCÊ TIROU UM PET ICON: <b>${pet.name}</b> (${pet.perkText})!`
                  : (isImpossible
                    ? `🌌🔥 IMPOSSÍVEL!! VOCÊ TIROU UM PET IMPOSSÍVEL: <b>${pet.name}</b> (${pet.perkText})!`
                    : `🥚 OVO CHOCADO! Você tirou: <b>${pet.rarityLabel} — ${pet.name}</b> (${pet.perkText})!`)))));
      }
      this.showToast(
        isCr7
          ? `⚽👑 SIIIUUU!! ${pet.name} (${pet.perkText})!`
          : (isAdm
            ? `🛡️👑 PET ADM!! ${pet.name} (${pet.perkText})!`
            : (isHyper
              ? `⚡🔥 PET HIPER!! ${pet.name} (${pet.perkText})!`
              : (isGoat
                ? `🐐🔥 PET GOAT!! ${pet.name} (${pet.perkText})!`
                : (isIcon
                  ? `💠✨ PET ICON!! ${pet.name} (${pet.perkText})!`
                  : (isImpossible ? `🌌🔥 PET IMPOSSÍVEL!! ${pet.name} (${pet.perkText})!` : `🥚 Você tirou ${pet.rarityLabel}: ${pet.name}!`))))),
        isHuge ? 'gold' : ''
      );
      this._saveState();
      this._updateHUD();
      this._renderPetsModal();
    }

    _toggleEquipPet(pet) {
      const count = (this.state.ownedPets && this.state.ownedPets[pet.id]) || 0;
      if (count <= 0) {
        SFX.playError();
        this.showToast(`🥚 Choque ovos acima para conseguir ${pet.name}!`, 'warn');
        return;
      }
      const idx = this.state.equippedPets.indexOf(pet.id);
      if (idx >= 0) {
        this.state.equippedPets.splice(idx, 1);
        SFX.playCoin();
        this.showToast(`Pet guardado: ${pet.name}`);
      } else {
        if (this.state.equippedPets.length >= 12) {
          this.state.equippedPets.shift();
        }
        this.state.equippedPets.push(pet.id);
        SFX.playCoin();
        this._spawnBurst(this.player.x, this.player.y + 2.2, this.player.z, pet.accentCol, 14);
        this.showToast(`🐾 Pet equipado: ${pet.name} (${pet.perkText})!`, 'gold');
      }
      this._saveState();
      this._updateHUD();
      this._renderPetsModal();
    }

    equipBestPets() {
      const owned = window.PET_CATALOG
        .filter((p) => (this.state.ownedPets && this.state.ownedPets[p.id] > 0))
        .sort((a, b) => b.cashAdd - a.cashAdd);
      if (owned.length === 0) {
        SFX.playError();
        this.showToast('🥚 Choque um ovo primeiro para ganhar seus primeiros pets!', 'warn');
        return;
      }
      this.state.equippedPets = owned.slice(0, 12).map((p) => p.id);
      SFX.playBuy();
      this._spawnBurst(this.player.x, this.player.y + 2.4, this.player.z, '#ffd43b', 22);
      this.showToast(`⚡ ${this.state.equippedPets.length} melhores pets equipados!`, 'gold');
      this._saveState();
      this._updateHUD();
      this._renderPetsModal();
    }

    _initInput() {
      window.addEventListener('resize', () => this.engine.resize());

      window.addEventListener('keydown', (e) => {
        // Ignore game hotkeys while typing in chat or multiplayer inputs
        const tag = document.activeElement && document.activeElement.tagName;
        if (tag === 'INPUT' || tag === 'TEXTAREA') return;

        const code = e.code;
        if (['Space', 'ArrowUp', 'ArrowDown', 'ArrowLeft', 'ArrowRight'].includes(code)) {
          e.preventDefault();
        }
        if (!this.keys[code]) {
          this.keys[code] = true;
          if (code === 'Space') this._tryJump();
          if (code === 'Digit1') this.toggleGear(1);
          if (code === 'Digit2') this.toggleGear(2);
          if (code === 'Digit3') this.toggleGear(3);
          if (code === 'KeyF') this.fireBlaster();
          if (code === 'KeyH') this.teleportHome();
          if (code === 'KeyG') this.startWave();
          if (code === 'KeyP') this.skipWave();
          if (code === 'KeyB') {
            this._renderBossGrid();
            this._openModal('bossModal');
          }
          if (code === 'KeyV') {
            this._renderWeaponsGrid();
            this._openModal('weaponsModal');
          }
          if (code === 'KeyX') {
            this._renderPetsModal();
            this._openModal('petsModal');
          }
          if (code === 'KeyM') {
            document.getElementById('mpNameInput').value = this.mp.playerName;
            this._updateMultiplayerUI();
            this._openModal('mpModal');
          }
        }
      });

      window.addEventListener('keyup', (e) => {
        this.keys[e.code] = false;
      });

      // Mouse Camera Orbit + Click to Shoot
      this.canvas.addEventListener('contextmenu', (e) => e.preventDefault());

      this.canvas.addEventListener('mousedown', (e) => {
        SFX.ensure();
        this.mouseDrag.active = true;
        this.mouseDrag.moved = false;
        this.mouseDrag.lastX = e.clientX;
        this.mouseDrag.lastY = e.clientY;
        this.mouseDrag.btn = e.button;
      });

      window.addEventListener('mousemove', (e) => {
        if (!this.mouseDrag.active) return;
        const dx = e.clientX - this.mouseDrag.lastX;
        const dy = e.clientY - this.mouseDrag.lastY;
        if (Math.hypot(dx, dy) > 3) this.mouseDrag.moved = true;
        this.mouseDrag.lastX = e.clientX;
        this.mouseDrag.lastY = e.clientY;

        this.cam.yaw -= dx * 0.0065;
        this.cam.pitch = clamp(this.cam.pitch + dy * 0.0055, 0.08, 1.18);
      });

      window.addEventListener('mouseup', () => {
        if (this.mouseDrag.active && !this.mouseDrag.moved && this.mouseDrag.btn === 0) {
          this.fireBlaster();
        }
        this.mouseDrag.active = false;
      });

      this.canvas.addEventListener('wheel', (e) => {
        e.preventDefault();
        this.cam.dist = clamp(this.cam.dist + e.deltaY * 0.015, 8.5, 36);
      }, { passive: false });
    }

    _initTouchControls() {
      const area = document.getElementById('joystickArea');
      const knob = document.getElementById('joystickKnob');
      let touchId = null;
      const maxR = 36;

      area.addEventListener('touchstart', (e) => {
        SFX.ensure();
        const t = e.changedTouches[0];
        touchId = t.identifier;
      });

      area.addEventListener('touchmove', (e) => {
        e.preventDefault();
        for (const t of e.changedTouches) {
          if (t.identifier !== touchId) continue;
          const rect = area.getBoundingClientRect();
          const cx = rect.left + rect.width / 2;
          const cy = rect.top + rect.height / 2;
          let dx = t.clientX - cx;
          let dy = t.clientY - cy;
          const d = Math.hypot(dx, dy);
          if (d > maxR) {
            dx = (dx / d) * maxR;
            dy = (dy / d) * maxR;
          }
          knob.style.left = (30 + dx) + 'px';
          knob.style.top = (30 + dy) + 'px';
          this.joyVec.x = dx / maxR;
          this.joyVec.y = dy / maxR;
        }
      }, { passive: false });

      const resetJoy = () => {
        touchId = null;
        this.joyVec.x = 0;
        this.joyVec.y = 0;
        knob.style.left = '30px';
        knob.style.top = '30px';
      };
      area.addEventListener('touchend', resetJoy);
      area.addEventListener('touchcancel', resetJoy);

      document.getElementById('touchJump').addEventListener('touchstart', (e) => {
        e.preventDefault();
        this._tryJump();
      });
      document.getElementById('touchFire').addEventListener('touchstart', (e) => {
        e.preventDefault();
        this.fireBlaster();
      });
    }

    // --- Gear & Actions ---
    toggleGear(slot) {
      if (slot === 1) {
        if (!this.state.unlocked.speed_coil) return;
        this.state.speedCoilOn = !this.state.speedCoilOn;
        SFX.playCoin();
        this.showToast(this.state.speedCoilOn ? '🔴 Mola de Velocidade ATIVADA!' : 'Mola de Velocidade desligada');
      } else if (slot === 2) {
        const w = this.getEquippedWeapon();
        if (!this.state.unlocked.blaster_gear && w.id === 'default') {
          this._renderWeaponsGrid();
          this._openModal('weaponsModal');
          return;
        }
        this.state.blasterOn = !this.state.blasterOn;
        SFX.playLaser(1.2);
        this.showToast(this.state.blasterOn ? `${w.icon} ${w.name} EQUIPADA! Clique ou aperte F!` : 'Arma guardada');
      } else if (slot === 3) {
        if (!this.state.unlocked.gravity_coil) return;
        this.state.gravityCoilOn = !this.state.gravityCoilOn;
        SFX.playJump(true);
        this.showToast(this.state.gravityCoilOn ? '🔵 Mola de Super Pulo ATIVADA!' : 'Mola de Super Pulo desligada');
      }
      this._updateHUD();
    }

    teleportHome() {
      this.player.x = 0;
      this.player.y = 0.6;
      this.player.z = 14.8;
      this.player.vx = 0;
      this.player.vy = 0;
      this.player.vz = 0;
      this.player.yaw = Math.PI;
      this.cam.yaw = 0.16;
      this._spawnBurst(0, 1.8, 14.8, '#48e5ff', 14);
      SFX.playJump(false);
    }

    _tryJump() {
      const p = this.player;
      const superJ = this.state.unlocked.gravity_coil && this.state.gravityCoilOn;
      if (p.onGround || p.coyote > 0) {
        p.vy = superJ ? 18.8 : 13.6;
        p.onGround = false;
        p.coyote = 0;
        p.jumpsLeft = superJ ? 1 : 0;
        SFX.playJump(superJ);
        this._spawnBurst(p.x, p.y + 0.1, p.z, superJ ? '#40c4ff' : '#ffffff', 6);
      } else if (p.jumpsLeft > 0) {
        p.vy = 16.8;
        p.jumpsLeft--;
        SFX.playJump(true);
        this._spawnBurst(p.x, p.y + 0.2, p.z, '#40c4ff', 10);
      }
    }

    fireBlaster() {
      const p = this.player;
      if (p.fireCooldown > 0) return;

      const av = this.getAvatarPreset();
      const w = this.getEquippedWeapon();
      const usingRare = w.id !== 'default';
      const isKnight = !!av.isKnight;
      const isSpecial = !!av.specialModel;
      const hasBlaster = !!this.state.unlocked.blaster_gear;
      const dmgMult = av.dmgBonus || 1.0;

      const range = usingRare ? w.range : (hasBlaster ? 40 : ((isKnight || isSpecial) ? 30 : 14));
      const baseDmg = usingRare ? w.dmg : (hasBlaster ? 44 : ((isKnight || isSpecial) ? 38 : 18));
      const dmg = Math.round(baseDmg * dmgMult * this.getPetDamageMultiplier());
      p.fireCooldown = usingRare ? w.cd : (hasBlaster ? 0.22 : ((isKnight || isSpecial) ? 0.30 : 0.45));
      p.fireAnim = 0.28;

      // Auto-target nearest enemy within range
      let bestEnemy = null;
      let bestDist = range;
      for (const e of this.enemies) {
        const d = Math.hypot(e.x - p.x, e.y + 1.4 - (p.y + 1.8), e.z - p.z);
        if (d < bestDist) {
          bestDist = d;
          bestEnemy = e;
        }
      }

      const sx = p.x + Math.sin(p.yaw) * 0.9;
      const sy = p.y + 2.0;
      const sz = p.z + Math.cos(p.yaw) * 0.9;

      let beamCol = usingRare ? w.beamCol : (hasBlaster ? '#00f5ff' : '#ffd54f');
      let thick = usingRare ? w.thick : (hasBlaster ? 0.22 : 0.14);
      if (!usingRare && !this.state.blasterOn) {
        if (av.tier === 'legend_boss') { beamCol = av.visor || '#ffd740'; thick = 0.80; }
        else if (av.specialModel === 'secret_cr7_skin') { beamCol = '#ffd740'; thick = 0.78; }
        else if (av.specialModel === 'secret_adm_skin') { beamCol = '#00ff66'; thick = 0.72; }
        else if (av.specialModel === 'secret_hyper_skin') { beamCol = '#ff00ff'; thick = 0.64; }
        else if (av.specialModel === 'secret_goat_skin') { beamCol = '#ffd740'; thick = 0.58; }
        else if (av.specialModel === 'secret_icon_skin') { beamCol = '#00f5ff'; thick = 0.56; }
        else if (av.specialModel === 'secret_eclipse_skin') { beamCol = '#ffab00'; thick = 0.50; }
        else if (av.specialModel === 'secret_dragon_skin') { beamCol = '#00f5ff'; thick = 0.48; }
        else if (av.specialModel === 'secret_void_skin') { beamCol = '#ffd740'; thick = 0.46; }
        else if (av.specialModel === 'boss_overlord') { beamCol = '#d39bff'; thick = 0.42; }
        else if (av.specialModel === 'vip_plus_dragon') { beamCol = '#ff6bff'; thick = 0.36; }
        else if (av.specialModel === 'vip_plus_plasma') { beamCol = '#ff6d00'; thick = 0.36; }
        else if (av.specialModel === 'vip_emperor') { beamCol = '#00f5ff'; thick = 0.32; }
        else if (isKnight) { beamCol = '#c56cf0'; thick = 0.32; }
      }

      let tx, ty, tz;
      if (bestEnemy) {
        tx = bestEnemy.x;
        ty = bestEnemy.y + 1.5 * bestEnemy.scale;
        tz = bestEnemy.z;
        p.yaw = Math.atan2(tx - p.x, tz - p.z);
        this._damageEnemy(bestEnemy, dmg);

        // Apply Rare Weapon Special Powers!
        if (usingRare) {
          if (w.special === 'chain') {
            // Chain Lightning / Cosmic Triple Slash onto up to 2 nearby enemies
            let chained = 0;
            for (const other of [...this.enemies]) {
              if (other === bestEnemy || chained >= 2) continue;
              if (Math.hypot(other.x - tx, other.z - tz) < 12) {
                chained++;
                this.lasers.push({
                  x1: tx, y1: ty, z1: tz,
                  x2: other.x, y2: other.y + 1.5 * other.scale, z2: other.z,
                  color: beamCol, thickness: thick * 0.8, life: 0.16, maxLife: 0.16
                });
                this._damageEnemy(other, Math.round(dmg * 0.7));
              }
            }
          } else if (w.special === 'aoe_fire' || w.special === 'aoe_ice' || w.special === 'aoe_shadow') {
            const rad = w.special === 'aoe_shadow' ? 7.8 : 6.8;
            this._spawnBurst(tx, ty, tz, beamCol, 18);
            for (const other of [...this.enemies]) {
              if (Math.hypot(other.x - tx, other.z - tz) < rad) {
                if (w.special === 'aoe_ice') other.slowTimer = 2.6;
                if (other !== bestEnemy) this._damageEnemy(other, Math.round(dmg * 0.6));
              }
            }
          } else if (w.special === 'dual_slash') {
            // Dual Sabers fire twin crossed crimson & gold slash beams + hit up to 2 nearby enemies!
            this.lasers.push({
              x1: sx - 0.7, y1: sy + 0.15, z1: sz,
              x2: tx, y2: ty + 0.35, z2: tz,
              color: '#ffd740', thickness: 0.32, life: 0.16, maxLife: 0.16
            });
            this._spawnBurst(tx, ty, tz, '#ff3838', 12);
            let extra = 0;
            for (const other of [...this.enemies]) {
              if (other === bestEnemy || extra >= 2) continue;
              if (Math.hypot(other.x - tx, other.z - tz) < 12) {
                extra++;
                this.lasers.push({
                  x1: tx, y1: ty, z1: tz,
                  x2: other.x, y2: other.y + 1.5 * other.scale, z2: other.z,
                  color: '#ff3838', thickness: 0.28, life: 0.16, maxLife: 0.16
                });
                this._damageEnemy(other, Math.round(dmg * 0.72));
              }
            }
          } else if (w.special === 'hyper_multi') {
            // Rainbow Hyper Cannon fires 3 dazzling prismatic beams!
            const rainbowCols = ['#ff4df0', '#00f5ff', '#ffd740'];
            this._spawnBurst(tx, ty, tz, '#ff4df0', 14);
            this._spawnBurst(tx, ty + 0.6, tz, '#00f5ff', 10);
            let extras = 0;
            for (const other of [...this.enemies]) {
              if (other === bestEnemy || extras >= 2) continue;
              if (Math.hypot(other.x - p.x, other.z - p.z) < range) {
                extras++;
                this.lasers.push({
                  x1: sx, y1: sy, z1: sz,
                  x2: other.x, y2: other.y + 1.5 * other.scale, z2: other.z,
                  color: rainbowCols[extras % 3], thickness: 0.36, life: 0.17, maxLife: 0.17
                });
                this._damageEnemy(other, Math.round(dmg * 0.75));
              }
            }
            // Extra visual twin side-beams when focusing Boss!
            if (extras === 0) {
              this.lasers.push({ x1: sx - 0.5, y1: sy + 0.3, z1: sz, x2: tx, y2: ty + 0.4, z2: tz, color: '#00f5ff', thickness: 0.30, life: 0.17, maxLife: 0.17 });
              this.lasers.push({ x1: sx + 0.5, y1: sy - 0.2, z1: sz, x2: tx, y2: ty - 0.3, z2: tz, color: '#ffd740', thickness: 0.30, life: 0.17, maxLife: 0.17 });
            }
          } else if (w.special === 'eclipse_nova') {
            // ✨ SECRETA: Twin Solar-Gold & Lunar-Violet beams + 9.5u Eclipse Nova blast!
            this.lasers.push({ x1: sx - 0.6, y1: sy + 0.25, z1: sz, x2: tx, y2: ty + 0.3, z2: tz, color: '#b366ff', thickness: 0.42, life: 0.18, maxLife: 0.18 });
            this._spawnBurst(tx, ty, tz, '#ffab00', 18);
            this._spawnBurst(tx, ty + 0.8, tz, '#b366ff', 14);
            for (const other of [...this.enemies]) {
              if (Math.hypot(other.x - tx, other.z - tz) < 9.5) {
                other.slowTimer = 2.8;
                if (other !== bestEnemy) this._damageEnemy(other, Math.round(dmg * 0.7));
              }
            }
          } else if (w.special === 'infinity_storm') {
            // 🌌 IMPOSSÍVEL: 4 Prismatic Infinity Beams + 11u Cosmic Storm AoE!
            const infCols = ['#ffd740', '#00f5ff', '#ff4df0', '#ff1744'];
            for (let b = 0; b < 3; b++) {
              this.lasers.push({
                x1: sx + (b - 1) * 0.75, y1: sy + (b % 2 === 0 ? 0.4 : -0.25), z1: sz,
                x2: tx, y2: ty + (b - 1) * 0.45, z2: tz,
                color: infCols[b], thickness: 0.40, life: 0.18, maxLife: 0.18
              });
            }
            this._spawnBurst(tx, ty, tz, '#ff4df0', 22);
            this._spawnBurst(tx, ty + 1.0, tz, '#ffd740', 16);
            for (const other of [...this.enemies]) {
              if (other !== bestEnemy && Math.hypot(other.x - tx, other.z - tz) < 11.5) {
                this._damageEnemy(other, Math.round(dmg * 0.78));
              }
            }
          } else if (w.special === 'icon_obliterate') {
            // 💠 ICON: 5 Sovereign Diamond-Gold-Rainbow Hyper-Beams + 14u Diamond Blast!
            const iconCols = ['#00f5ff', '#ffd740', '#ffffff', '#ff4df0'];
            for (let b = 0; b < 4; b++) {
              this.lasers.push({
                x1: sx + (b - 1.5) * 0.65, y1: sy + (b % 2 === 0 ? 0.5 : -0.2), z1: sz,
                x2: tx, y2: ty + (b - 1.5) * 0.4, z2: tz,
                color: iconCols[b], thickness: 0.46, life: 0.19, maxLife: 0.19
              });
            }
            this._spawnBurst(tx, ty, tz, '#00f5ff', 28);
            this._spawnBurst(tx, ty + 1.2, tz, '#ffd740', 22);
            for (const other of [...this.enemies]) {
              if (other !== bestEnemy && Math.hypot(other.x - tx, other.z - tz) < 14.0) {
                other.slowTimer = 3.0;
                this._damageEnemy(other, Math.round(dmg * 0.85));
              }
            }
          } else if (w.special === 'goat_chaos') {
            // 🐐 ARMA CABRA (GOAT): 4 Blazing Golden-White GOAT Beams + 15u Explosion + "BÉÉÉ!" popup!
            const goatCols = ['#ffd740', '#ffffff', '#ffab00'];
            for (let b = 0; b < 3; b++) {
              this.lasers.push({
                x1: sx + (b - 1) * 0.7, y1: sy + (b === 1 ? 0.5 : -0.15), z1: sz,
                x2: tx, y2: ty + (b - 1) * 0.45, z2: tz,
                color: goatCols[b], thickness: 0.46, life: 0.19, maxLife: 0.19
              });
            }
            this._spawnBurst(tx, ty, tz, '#ffd740', 26);
            this._spawnBurst(tx, ty + 1.0, tz, '#ffffff', 20);
            if (Math.random() < 0.55) {
              this._spawnFloatingPop(tx, ty + 2.4, tz, '🐐 BÉÉÉ!', 'gold');
            }
            for (const other of [...this.enemies]) {
              if (other !== bestEnemy && Math.hypot(other.x - tx, other.z - tz) < 15.0) {
                this._damageEnemy(other, Math.round(dmg * 0.88));
              }
            }
          } else if (w.special === 'hyper_overdrive') {
            // ⚡ ARMA HIPER: 6 Hyper-Speed Multi-Color Beams + 18u Mega Hyper Explosion!
            const hCols = ['#00f5ff', '#ff00ff', '#ffd740', '#00ff88', '#ffffff'];
            for (let b = 0; b < 5; b++) {
              this.lasers.push({
                x1: sx + (b - 2) * 0.55, y1: sy + (b % 2 === 0 ? 0.55 : -0.25), z1: sz,
                x2: tx, y2: ty + (b - 2) * 0.4, z2: tz,
                color: hCols[b], thickness: 0.48, life: 0.16, maxLife: 0.16
              });
            }
            this._spawnBurst(tx, ty, tz, '#00f5ff', 28);
            this._spawnBurst(tx, ty + 1.2, tz, '#ff00ff', 24);
            for (const other of [...this.enemies]) {
              if (other !== bestEnemy && Math.hypot(other.x - tx, other.z - tz) < 18.0) {
                other.slowTimer = 3.0;
                this._damageEnemy(other, Math.round(dmg * 0.9));
              }
            }
          } else if (w.special === 'adm_ban') {
            // 🛡️ MARTELO BAN ADM: 7 Matrix/Gold/Crimson BAN Beams + 22u Mega Smash + Instant :give cash bonus!
            const aCols = ['#00ff66', '#ffd740', '#ff1744', '#00f5ff', '#ffffff', '#00ff66'];
            for (let b = 0; b < 6; b++) {
              this.lasers.push({
                x1: sx + (b - 2.5) * 0.58, y1: sy + (b % 2 === 0 ? 0.65 : -0.25), z1: sz,
                x2: tx, y2: ty + (b - 2.5) * 0.42, z2: tz,
                color: aCols[b], thickness: 0.54, life: 0.18, maxLife: 0.18
              });
            }
            this._spawnBurst(tx, ty, tz, '#00ff66', 32);
            this._spawnBurst(tx, ty + 1.4, tz, '#ffd740', 26);
            this._spawnBurst(tx, ty + 2.2, tz, '#ff1744', 18);
            const admBonus = Math.round(15000 * this.getGlobalMultiplier());
            this.state.cash += admBonus;
            this.state.totalEarned += admBonus;
            if (Math.random() < 0.55) {
              this._spawnFloatingPop(tx, ty + 2.8, tz, '🛡️ :BAN! +' + formatMoney(admBonus), 'gold');
            }
            for (const other of [...this.enemies]) {
              if (other !== bestEnemy && Math.hypot(other.x - tx, other.z - tz) < 22.0) {
                other.slowTimer = 4.0;
                this._damageEnemy(other, Math.round(dmg * 0.95));
              }
            }
          } else if (w.special === 'cr7_siuuu') {
            // ⚽ CANHÃO BOLA DE OURO CR7: 7 Golden/Portugal SIIIUUU Shots + 24u Stadium Blast + Gol Bonus!
            const cCols = ['#ffd740', '#d50000', '#00c853', '#ffffff', '#ffd740', '#ff1744'];
            for (let b = 0; b < 6; b++) {
              this.lasers.push({
                x1: sx + (b - 2.5) * 0.60, y1: sy + (b % 2 === 0 ? 0.68 : -0.22), z1: sz,
                x2: tx, y2: ty + (b - 2.5) * 0.44, z2: tz,
                color: cCols[b], thickness: 0.58, life: 0.18, maxLife: 0.18
              });
            }
            this._spawnBurst(tx, ty, tz, '#ffd740', 36);
            this._spawnBurst(tx, ty + 1.4, tz, '#d50000', 26);
            this._spawnBurst(tx, ty + 2.2, tz, '#00c853', 20);
            const golBonus = Math.round(25000 * this.getGlobalMultiplier());
            this.state.cash += golBonus;
            this.state.totalEarned += golBonus;
            if (Math.random() < 0.6) {
              this._spawnFloatingPop(tx, ty + 3.0, tz, '⚽ SIIIUUU!! +' + formatMoney(golBonus), 'gold');
            }
            for (const other of [...this.enemies]) {
              if (other !== bestEnemy && Math.hypot(other.x - tx, other.z - tz) < 24.0) {
                other.slowTimer = 4.5;
                this._damageEnemy(other, Math.round(dmg * 0.98));
              }
            }
          } else if (w.special === 'turbo_storm') {
            // 🚀 CANHÃO TURBO SUPERSÔNICO: 8 Mach-Speed Turbo Beams + 26u Sonic Boom + Turbo Cash Bonus!
            const tCols = ['#00e5ff', '#ff6d00', '#ffffff', '#ffd740', '#00b0ff', '#ff3d00', '#00f5ff'];
            for (let b = 0; b < 7; b++) {
              this.lasers.push({
                x1: sx + (b - 3) * 0.55, y1: sy + (b % 2 === 0 ? 0.65 : -0.22), z1: sz,
                x2: tx, y2: ty + (b - 3) * 0.36, z2: tz,
                color: tCols[b], thickness: 0.56, life: 0.14, maxLife: 0.14
              });
            }
            this._spawnBurst(tx, ty, tz, '#00e5ff', 36);
            this._spawnBurst(tx, ty + 1.4, tz, '#ff6d00', 28);
            const turboBonus = Math.round(35000 * this.getGlobalMultiplier());
            this.state.cash += turboBonus;
            this.state.totalEarned += turboBonus;
            if (Math.random() < 0.55) {
              this._spawnFloatingPop(tx, ty + 3.0, tz, '🚀 TURBO!! +' + formatMoney(turboBonus), 'gold');
            }
            for (const other of [...this.enemies]) {
              if (other !== bestEnemy && Math.hypot(other.x - tx, other.z - tz) < 26.0) {
                other.slowTimer = 5.0;
                this._damageEnemy(other, Math.round(dmg * 0.98));
              }
            }
          }
        }
      } else {
        if (!usingRare && !hasBlaster && !isKnight && !isSpecial) return;
        tx = sx + Math.sin(p.yaw) * 20;
        ty = sy;
        tz = sz + Math.cos(p.yaw) * 20;
      }

      this.lasers.push({
        x1: sx, y1: sy, z1: sz,
        x2: tx, y2: ty, z2: tz,
        color: beamCol,
        thickness: thick,
        life: 0.16, maxLife: 0.16
      });
      if (this.mp && this.mp.connected) {
        this.mp.sendEvent('attack', {
          x1: sx, y1: sy, z1: sz,
          x2: tx, y2: ty, z2: tz,
          color: beamCol,
          thickness: thick,
          dmg,
          hitBoss: !!(bestEnemy && bestEnemy.isFinalBoss),
          tx: bestEnemy ? bestEnemy.x : undefined,
          tz: bestEnemy ? bestEnemy.z : undefined
        });
      }
      if (usingRare && w.id === 'cr7_ball_cannon') {
        SFX.playSiuuu();
      } else if (usingRare && w.id === 'goat_gun') {
        SFX.playGoat();
      } else {
        SFX.playLaser(usingRare ? (w.special === 'aoe_shadow' ? 0.55 : 1.05) : (av.specialModel === 'boss_overlord' ? 0.58 : (isKnight || isSpecial ? 0.78 : 1.15)));
      }
    }

    // --- Robot Waves (Tower Defense Mode) ---
    startWave(fromRemote = false) {
      if (this.waveActive) {
        if (!fromRemote) this.showToast('🤖 Uma onda já está acontecendo!', 'warn');
        return;
      }
      this.waveActive = true;
      const w = this.state.wave;
      this.waveToSpawn = 4 + Math.min(12, w * 2);
      this.waveSpawnTimer = 0.2;
      SFX.playBuy();
      if (!fromRemote) {
        this.showToast(`🤖 Onda ${w} iniciada! Defenda sua base!`, 'gold');
        if (this.mp && this.mp.connected) this.mp.sendEvent('start_wave', { wave: w });
      }
      this._updateHUD();
    }

    skipWave(fromRemote = false) {
      const prevWave = this.state.wave;
      // Clear any remaining regular robots from the skipped wave in a flash (keep Final Boss!)
      for (const e of this.enemies) {
        if (!e.isFinalBoss) this._spawnBurst(e.x, e.y + 1.5, e.z, '#00f5ff', 8);
      }
      this.enemies = this.enemies.filter((e) => e.isFinalBoss);

      const skipBonus = Math.round(75 * prevWave * this.getGlobalMultiplier());
      this.state.cash += skipBonus;
      this.state.wave = prevWave + 1;

      // Immediately launch the next wave!
      this.waveActive = true;
      const w = this.state.wave;
      this.waveToSpawn = 4 + Math.min(12, w * 2);
      this.waveSpawnTimer = 0.2;

      SFX.playCoin();
      if (!fromRemote) {
        this.showToast(`⏭️ Onda ${prevWave} pulada! (+${formatMoney(skipBonus)}) — Iniciando Onda ${w}!`, 'gold');
        if (this.mp && this.mp.connected) this.mp.sendEvent('skip_wave', { wave: w });
      }
      this._saveState();
      this._updateHUD();
    }

    getActiveFinalBoss() {
      return this.enemies.find((e) => e.isFinalBoss) || null;
    }

    spawnFinalBoss(bossTypeId = 'shadow', fromRemote = false) {
      if (this.getActiveFinalBoss()) {
        if (!fromRemote) this.showToast('💀 Já existe um Chefe lutando na rua!', 'warn');
        return;
      }
      const cfg = window.BOSS_TYPES.find((b) => b.id === bossTypeId) || window.BOSS_TYPES[0];
      const lv = this.state.bossLevel || 1;
      const maxHp = Math.round(cfg.baseHp * (1 + (lv - 1) * 0.55));
      const reward = Math.round(cfg.baseReward * lv * this.getGlobalMultiplier());
      const boss = {
        id: 'final_boss_' + Math.random().toString(36).slice(2, 7),
        bossType: cfg.id,
        bossCfg: cfg,
        x: -7.5,
        y: 0,
        z: 20.5,
        speed: cfg.speed,
        hp: maxHp,
        maxHp,
        reward,
        isBoss: true,
        isFinalBoss: true,
        bossLevel: lv,
        scale: cfg.scale,
        phase: 0,
        yaw: Math.PI,
        hitFlash: 0,
        slowTimer: 0,
        gateHits: 0,
        patrolDir: 1,
        abilityCd: 2.8,
        abilityCycle: 0,
        casting: null,
        castStatusText: `⚡ ${cfg.desc}`,
        shieldTimer: 0,
        dashTimer: 0,
        dashVx: 0,
        dashVz: 0
      };
      this.enemies.push(boss);
      this.screenShake = 0.48;
      SFX.playBossSpawn();
      this._spawnBurst(boss.x, 3.2, boss.z, cfg.themeCol, 34);
      this._spawnBurst(boss.x, 5.8, boss.z, '#ffffff', 16);
      if (!fromRemote) {
        this.showToast(`${cfg.icon} ${cfg.name.toUpperCase()} Nv.${lv} APARECEU!`, 'gold');
        if (this.mp && this.mp.connected) this.mp.sendEvent('spawn_boss', { bossType: cfg.id, level: lv });
      }
      this._updateHUD();
    }

    _spawnBossMinion(bx, bz, kind = 'specter') {
      const lv = this.state.bossLevel || 1;
      const baseMinHp = kind === 'cr7' ? 920 : (kind === 'adm' ? 680 : (kind === 'hyper' ? 460 : (kind === 'icon' ? 320 : (kind === 'goat' ? 240 : (kind === 'void' ? 160 : (kind === 'frost' ? 110 : (kind === 'magma' ? 95 : 75)))))));
      const baseMinRew = kind === 'cr7' ? 2600 : (kind === 'adm' ? 1800 : (kind === 'hyper' ? 950 : (kind === 'icon' ? 500 : (kind === 'goat' ? 380 : (kind === 'void' ? 140 : (kind === 'frost' ? 75 : (kind === 'magma' ? 60 : 45)))))));
      const hp = Math.round(baseMinHp * (1 + (lv - 1) * 0.35));
      const reward = Math.round(baseMinRew * lv * this.getGlobalMultiplier());
      const ang = Math.random() * Math.PI * 2;
      const sx = clamp(bx + Math.cos(ang) * 5.0, -24, 24);
      const sz = clamp(bz + Math.sin(ang) * 3.2, 15.5, 24.0);
      this.enemies.push({
        id: 'min_' + Math.random().toString(36).slice(2, 8),
        x: sx, y: 0, z: sz,
        speed: kind === 'cr7' ? 7.4 : (kind === 'adm' ? 7.0 : (kind === 'hyper' ? 6.5 : (kind === 'icon' ? 6.0 : (kind === 'void' ? 5.8 : (kind === 'frost' ? 4.8 : 5.2))))),
        hp, maxHp: hp,
        reward,
        isBoss: false,
        minionKind: kind,
        isSpecter: kind === 'specter',
        scale: kind === 'cr7' ? 1.54 : (kind === 'adm' ? 1.50 : (kind === 'hyper' ? 1.44 : (kind === 'icon' ? 1.38 : (kind === 'void' ? 1.28 : (kind === 'magma' ? 1.18 : 1.05))))),
        phase: Math.random() * 6.28,
        yaw: Math.PI,
        hitFlash: 0,
        slowTimer: 0,
        gateHits: 0
      });
      const col = kind === 'cr7' ? '#ffd740' : (kind === 'adm' ? '#00ff66' : (kind === 'hyper' ? '#ff00ff' : (kind === 'icon' ? '#00f5ff' : (kind === 'void' ? '#ffd740' : (kind === 'magma' ? '#ff6d00' : (kind === 'frost' ? '#40f0ff' : '#c77dff'))))));
      this._spawnBurst(sx, 1.8, sz, col, 14);
    }

    _spawnEnemy(isBoss = false) {
      const w = this.state.wave;
      const fromLeft = Math.random() < 0.5;
      const baseHp = (isBoss ? 220 : 60) * (1 + (w - 1) * 0.35);
      const reward = Math.round((isBoss ? 180 : 35) * (1 + (w - 1) * 0.45) * this.getGlobalMultiplier());
      this.enemies.push({
        id: 'bot_' + Math.random().toString(36).slice(2, 8),
        x: fromLeft ? -29 : 29,
        y: 0,
        z: 20 + (Math.random() - 0.5) * 2.2,
        speed: isBoss ? 3.2 : (4.3 + Math.min(2.2, w * 0.18)),
        hp: baseHp,
        maxHp: baseHp,
        reward,
        isBoss,
        scale: isBoss ? 1.55 : 1.0,
        phase: Math.random() * 6.28,
        hitFlash: 0,
        gateHits: 0
      });
    }

    _damageEnemy(enemy, dmg) {
      let actualDmg = dmg;
      if (enemy.isFinalBoss && enemy.shieldTimer > 0) {
        actualDmg = Math.max(4, Math.round(dmg * 0.35));
        if (Math.random() < 0.35) {
          this._spawnBurst(enemy.x, enemy.y + 3.2, enemy.z, '#e0aaff', 5);
        }
      }
      enemy.hp -= actualDmg;
      enemy.hitFlash = 0.12;
      this._spawnBurst(enemy.x, enemy.y + 1.5 * enemy.scale, enemy.z, enemy.isFinalBoss ? '#c77dff' : '#ff6b6b', 6);
      if (enemy.hp <= 0) {
        const idx = this.enemies.indexOf(enemy);
        if (idx >= 0) this.enemies.splice(idx, 1);
        this.state.cash += enemy.reward;
        if (enemy.isFinalBoss) {
          const cfg = enemy.bossCfg || window.BOSS_TYPES[0];
          this.state.bossLevel = (this.state.bossLevel || 1) + 1;
          this.state.bossKills = (this.state.bossKills || 0) + 1;
          if (cfg.isSecretBoss) {
            this.state.secretBossKills = (this.state.secretBossKills || 0) + 1;
          }
          this.screenShake = 0.55;
          SFX.playRebirth();
          this._spawnFirework(enemy.x, 7.5, enemy.z);
          this._spawnFirework(enemy.x - 4, 9.5, enemy.z);
          this._spawnFirework(enemy.x + 4, 9.5, enemy.z);
          this._spawnBurst(enemy.x, 3.5, enemy.z, '#ffd43b', 36);
          this._spawnFloatingPop(enemy.x, 6.2, enemy.z, '🏆 +' + formatMoney(enemy.reward), 'gold');
          this.showToast(`🏆 ${cfg.name.toUpperCase()} DERROTADO! Bônus +${formatMoney(enemy.reward)}!`, 'gold');

          // Boss Skin Drop Roll (2% Shadow Overlord / 4% Secret Void Boss!)
          if (cfg.skinDropId && !this.state.unlockedSkins[cfg.skinDropId]) {
            const roll = Math.random() * 100;
            const skinObj = window.AVATAR_PRESETS.find((a) => a.id === cfg.skinDropId);
            const sName = skinObj ? skinObj.name : 'Skin do Chefe';
            if (roll < cfg.skinDropChance) {
              this.state.unlockedSkins[cfg.skinDropId] = true;
              this.state.avatarId = cfg.skinDropId;
              this._spawnFirework(this.player.x, 9, this.player.z);
              this._spawnFirework(this.player.x, 11, this.player.z);
              this.showToast(`🔥 DROP EXCLUSIVO (${cfg.skinDropChance}%)!! VOCÊ GANHOU A SKIN: ${sName}!`, 'gold');
            } else {
              const kills = cfg.id === 'secret_void' ? this.state.secretBossKills : this.state.bossKills;
              this.showToast(`🎲 Drop de ${sName} (${cfg.skinDropChance}%): Não caiu desta vez! (Derrotados: ${kills})`);
            }
          }

          // Boss Rare Weapon Drop Roll!
          if (cfg.weaponDropId && !this.state.unlockedWeapons[cfg.weaponDropId]) {
            const wRoll = Math.random() * 100;
            const wObj = window.RARE_WEAPONS.find((rw) => rw.id === cfg.weaponDropId);
            if (wObj && wRoll < cfg.weaponDropChance) {
              this.state.unlockedWeapons[wObj.id] = true;
              this.state.equippedWeapon = wObj.id;
              this.state.blasterOn = true;
              this._spawnFirework(this.player.x, 10, this.player.z);
              this.showToast(`⚔️🔥 DROP RARO (${cfg.weaponDropChance}%)!! Você ganhou: ${wObj.name}!`, 'gold');
            } else if (wObj) {
              this.showToast(`🎲 Drop de ${wObj.name} (${cfg.weaponDropChance}%): Tente de novo!`);
            }
          }

          // Secret Boss Exclusive: chance to drop a FREE IMPOSSÍVEL Pet!
          if (cfg.impossiblePetDropChance) {
            const pRoll = Math.random() * 100;
            if (pRoll < cfg.impossiblePetDropChance) {
              const impPool = ['impossible_galaxy_god', 'impossible_infinity_titan'];
              const pickId = impPool[Math.floor(Math.random() * impPool.length)];
              const pObj = window.PET_CATALOG.find((pt) => pt.id === pickId);
              if (pObj) {
                this.state.ownedPets[pObj.id] = (this.state.ownedPets[pObj.id] || 0) + 1;
                if (this.state.equippedPets.length < 12 && !this.state.equippedPets.includes(pObj.id)) {
                  this.state.equippedPets.push(pObj.id);
                }
                this._spawnFirework(this.player.x, 11, this.player.z);
                this.showToast(`🌌🔥 DROP SECRETO (${cfg.impossiblePetDropChance}%)!! VOCÊ GANHOU O PET IMPOSSÍVEL: ${pObj.name}!`, 'gold');
              }
            }
          }

          // Secret Boss #2 & #3 Exclusive: chance to drop a FREE 💠 ICON Pet (incl. Maldini & Zidane!)
          if (cfg.iconPetDropChance) {
            const iRoll = Math.random() * 100;
            if (iRoll < cfg.iconPetDropChance) {
              const iconPool = ['icon_guardian', 'icon_enrico_supreme', 'pet_maldini', 'pet_zidane'];
              const pickId = iconPool[Math.floor(Math.random() * iconPool.length)];
              const iObj = window.PET_CATALOG.find((pt) => pt.id === pickId);
              if (iObj) {
                this.state.ownedPets[iObj.id] = (this.state.ownedPets[iObj.id] || 0) + 1;
                if (this.state.equippedPets.length < 12 && !this.state.equippedPets.includes(iObj.id)) {
                  this.state.equippedPets.push(iObj.id);
                }
                this._spawnFirework(this.player.x, 12, this.player.z);
                this._spawnFirework(this.player.x - 3, 10, this.player.z);
                this.showToast(`💠✨ DROP SUPREMO (${cfg.iconPetDropChance}%)!! VOCÊ GANHOU O PET ICON: ${iObj.name}!`, 'gold');
              }
            }
          }
          // Boss Cabra Exclusive: 12% chance to drop the GOAT Pet!
          if (cfg.goatPetDropChance) {
            const gRoll = Math.random() * 100;
            if (gRoll < cfg.goatPetDropChance) {
              const gObj = window.PET_CATALOG.find((pt) => pt.id === 'pet_goat');
              if (gObj) {
                this.state.ownedPets[gObj.id] = (this.state.ownedPets[gObj.id] || 0) + 1;
                if (this.state.equippedPets.length < 12 && !this.state.equippedPets.includes(gObj.id)) {
                  this.state.equippedPets.push(gObj.id);
                }
                SFX.playGoat();
                this._spawnFirework(this.player.x, 12, this.player.z);
                this.showToast(`🐐🔥 DROP GOAT (${cfg.goatPetDropChance}%)!! VOCÊ GANHOU O PET: ${gObj.name}!`, 'gold');
              }
            }
          }
          // Boss HIPER Exclusive: 15% chance to drop a HIPER Pet!
          if (cfg.hyperPetDropChance) {
            const hRoll = Math.random() * 100;
            if (hRoll < cfg.hyperPetDropChance) {
              const hPool = window.PET_CATALOG.filter((pt) => pt.rarity === 'hiper');
              const hObj = hPool[Math.floor(Math.random() * hPool.length)];
              if (hObj) {
                this.state.ownedPets[hObj.id] = (this.state.ownedPets[hObj.id] || 0) + 1;
                if (this.state.equippedPets.length < 12 && !this.state.equippedPets.includes(hObj.id)) {
                  this.state.equippedPets.push(hObj.id);
                }
                SFX.playRebirth();
                this._spawnFirework(this.player.x, 13, this.player.z);
                this._spawnFirework(this.player.x + 3, 11, this.player.z);
                this.showToast(`⚡🔥 DROP HIPER (${cfg.hyperPetDropChance}%)!! VOCÊ GANHOU O PET: ${hObj.name}!`, 'gold');
              }
            }
          }
          // Boss ADM Exclusive: 18% chance to drop an ADM Pet!
          if (cfg.admPetDropChance) {
            const aRoll = Math.random() * 100;
            if (aRoll < cfg.admPetDropChance) {
              const aPool = window.PET_CATALOG.filter((pt) => pt.rarity === 'adm');
              const aObj = aPool[Math.floor(Math.random() * aPool.length)];
              if (aObj) {
                this.state.ownedPets[aObj.id] = (this.state.ownedPets[aObj.id] || 0) + 1;
                if (this.state.equippedPets.length < 12 && !this.state.equippedPets.includes(aObj.id)) {
                  this.state.equippedPets.push(aObj.id);
                }
                SFX.playRebirth();
                this._spawnFirework(this.player.x, 14, this.player.z);
                this._spawnFirework(this.player.x - 3, 12, this.player.z);
                this._spawnFirework(this.player.x + 3, 12, this.player.z);
                this.showToast(`🛡️👑 DROP ADM (${cfg.admPetDropChance}%)!! VOCÊ GANHOU O PET: ${aObj.name}!`, 'gold');
              }
            }
          }
          // Boss CR7 Exclusive: 22% chance to drop Cristiano Ronaldo (CR7) Pet!
          if (cfg.cr7PetDropChance) {
            const cRoll = Math.random() * 100;
            if (cRoll < cfg.cr7PetDropChance) {
              const cObj = window.PET_CATALOG.find((pt) => pt.id === 'pet_cr7');
              if (cObj) {
                this.state.ownedPets[cObj.id] = (this.state.ownedPets[cObj.id] || 0) + 1;
                if (this.state.equippedPets.length < 12 && !this.state.equippedPets.includes(cObj.id)) {
                  this.state.equippedPets.push(cObj.id);
                }
                SFX.playSiuuu();
                this._spawnFirework(this.player.x, 14, this.player.z);
                this._spawnFirework(this.player.x - 3, 12, this.player.z);
                this._spawnFirework(this.player.x + 3, 12, this.player.z);
                this.showToast(`⚽👑 SIIIUUU!! DROP CR7 (${cfg.cr7PetDropChance}%)!! VOCÊ GANHOU O PET: ${cObj.name}!`, 'gold');
              }
            }
          }
          this._saveState();
        } else {
          SFX.playEnemyDefeat();
          this._spawnBurst(enemy.x, enemy.y + 1.6, enemy.z, '#ffd43b', 18);
          this._spawnFloatingPop(enemy.x, enemy.y + 2.8, enemy.z, '+' + formatMoney(enemy.reward), 'gold');
        }
        this._updateHUD();
      } else if (enemy.isFinalBoss) {
        this._updateBossHUD(enemy);
      }
    }

    _updateBossHUD(boss) {
      const hud = document.getElementById('bossHud');
      const btn = document.getElementById('bossBtn');
      hud.classList.remove(
        'theme-volcano', 'theme-glacial', 'theme-secret', 'theme-dragon',
        'theme-eclipse', 'theme-icon', 'theme-goat', 'theme-hyper', 'theme-adm', 'theme-cr7',
        'theme-beckham', 'theme-messi', 'theme-neymar', 'theme-pele', 'theme-ronaldinho', 'theme-mbappe'
      );
      if (!boss) {
        hud.classList.add('hidden');
        btn.classList.remove('active');
        return;
      }
      const cfg = boss.bossCfg || window.BOSS_TYPES[0];
      if (cfg.id === 'volcano') hud.classList.add('theme-volcano');
      if (cfg.id === 'glacial') hud.classList.add('theme-glacial');
      if (cfg.id === 'secret_void') hud.classList.add('theme-secret');
      if (cfg.id === 'secret_dragon') hud.classList.add('theme-dragon');
      if (cfg.id === 'secret_eclipse') hud.classList.add('theme-eclipse');
      if (cfg.id === 'secret_icon') hud.classList.add('theme-icon');
      if (cfg.id === 'secret_goat') hud.classList.add('theme-goat');
      if (cfg.id === 'secret_hyper') hud.classList.add('theme-hyper');
      if (cfg.id === 'secret_adm') hud.classList.add('theme-adm');
      if (cfg.id === 'secret_cr7') hud.classList.add('theme-cr7');
      if (cfg.id === 'boss_beckham') hud.classList.add('theme-beckham');
      if (cfg.id === 'boss_messi') hud.classList.add('theme-messi');
      if (cfg.id === 'boss_neymar') hud.classList.add('theme-neymar');
      if (cfg.id === 'boss_pele') hud.classList.add('theme-pele');
      if (cfg.id === 'boss_ronaldinho') hud.classList.add('theme-ronaldinho');
      if (cfg.id === 'boss_mbappe') hud.classList.add('theme-mbappe');
      hud.classList.remove('hidden');
      btn.classList.add('active');
      document.getElementById('bossTitle').textContent =
        `${cfg.titlePrefix} (Nv. ${boss.bossLevel || 1})`;
      const hpCur = Math.max(0, Math.ceil(boss.hp));
      const hpMax = Math.ceil(boss.maxHp);
      document.getElementById('bossHpText').textContent =
        `${hpCur.toLocaleString('pt-BR')} / ${hpMax.toLocaleString('pt-BR')} HP`;
      document.getElementById('bossBarFill').style.width =
        Math.max(0, Math.min(100, (boss.hp / boss.maxHp) * 100)).toFixed(1) + '%';
      const abEl = document.getElementById('bossAbilityTag');
      abEl.textContent = boss.castStatusText || `⚡ ${cfg.desc}`;
      abEl.classList.toggle('casting', !!(boss.casting || boss.shieldTimer > 0));
    }

    // --- Rebirth ---
    performRebirth() {
      this.state.rebirths += 1;
      this.state.cash = 0;
      this.state.pendingCash = 0;
      this.state.unlocked = {};
      this.state.speedCoilOn = false;
      this.state.gravityCoilOn = false;
      this.state.blasterOn = false;
      this.buildAnim = {};
      this.cubes = [];
      this.enemies = [];
      this.shockwaves = [];
      this.meteors = [];
      this.waveActive = false;
      this.waveToSpawn = 0;
      this._rebuildColliders();
      this.teleportHome();
      SFX.playRebirth();
      this._spawnBurst(0, 3.0, 16.5, '#ffd43b', 36);
      this.showToast(`👑 RENASCIMENTO #${this.state.rebirths}! Agora você ganha ${this.state.rebirths + 1}x dinheiro!`, 'gold');
      this._saveState();
      this._updateHUD();
    }

    // --- Tycoon Pad Unlocking ---
    isItemAvailable(item) {
      if (this.state.unlocked[item.id]) return false;
      for (const req of item.requires) {
        if (!this.state.unlocked[req]) return false;
      }
      return true;
    }

    getNextRecommendedPad() {
      const avail = window.TYCOON_ITEMS.filter((it) => this.isItemAvailable(it));
      if (avail.length === 0) return null;
      avail.sort((a, b) => a.cost - b.cost);
      return avail[0];
    }

    _tryBuyPad(item) {
      if (this.state.cash < item.cost) {
        SFX.playError();
        this._spawnFloatingPop(item.pad[0], item.pad[1] + 1.8, item.pad[2], 'Falta ' + formatMoney(item.cost - this.state.cash), 'error');
        return;
      }
      this.state.cash -= item.cost;
      this.state.unlocked[item.id] = true;
      this.buildAnim[item.id] = 0.01;

      // Auto-equip gear when unlocked!
      if (item.id === 'speed_coil') this.state.speedCoilOn = true;
      if (item.id === 'blaster_gear') this.state.blasterOn = true;
      if (item.id === 'gravity_coil') this.state.gravityCoilOn = true;

      this._rebuildColliders();
      SFX.playBuy();
      this._spawnBurst(item.pad[0], item.pad[1] + 1.4, item.pad[2], '#38ff8c', 22);
      this._spawnFloatingPop(item.pad[0], item.pad[1] + 2.2, item.pad[2], item.icon + ' ' + item.name + '!', 'gold');
      this.showToast(`${item.icon} ${item.name} desbloqueado! ${item.desc}`);

      if (item.id === 'torre_andar_7') {
        SFX.playRebirth();
        this.showToast('👑🏙️ 7º ANDAR CONSTRUÍDO! Use o Elevador para subir na Cobertura VIP!', 'gold');
        this._spawnFirework(0, 46, -28);
        this._spawnFirework(-4, 42, -28);
        this._spawnFirework(4, 42, -28);
      }

      if (item.id === 'mega_rocket') {
        SFX.playRebirth();
        this.showToast('🚀 PARABÉNS! Você completou o Mega Tycoon 3D! Agora pode Renascer!', 'gold');
        this._spawnFirework(0, 24, 0);
      }

      this._saveState();
      this._updateHUD();
    }

    _collectPendingCash(showEffect = true) {
      if (this.state.pendingCash < 1) return;
      const amt = Math.floor(this.state.pendingCash);
      this.state.pendingCash -= amt;
      this.state.cash += amt;
      if (showEffect) {
        SFX.playCash();
        this._spawnBurst(-1.8, 1.4, 7.5, '#ffd43b', 16);
        this._spawnFloatingPop(-1.8, 2.5, 7.5, '+' + formatMoney(amt), 'gold');
      }
      this._updateHUD();
    }

    // --- Particle & Toast Helpers ---
    _spawnBurst(x, y, z, color, count = 12) {
      for (let i = 0; i < count; i++) {
        if (this.particles.length > 220) break;
        const a = Math.random() * Math.PI * 2;
        const sp = 2.0 + Math.random() * 6.0;
        this.particles.push({
          x, y, z,
          vx: Math.cos(a) * sp,
          vy: 3.0 + Math.random() * 6.5,
          vz: Math.sin(a) * sp,
          size: 0.22 + Math.random() * 0.28,
          color,
          life: 0.45 + Math.random() * 0.45,
          maxLife: 0.9
        });
      }
    }

    _spawnFirework(x, y, z) {
      const colors = ['#ff4757', '#ffd32a', '#2ed573', '#1e90ff', '#e056fd', '#00f5ff'];
      const col = colors[Math.floor(Math.random() * colors.length)];
      for (let i = 0; i < 28; i++) {
        if (this.particles.length > 260) break;
        const theta = Math.random() * Math.PI * 2;
        const phi = Math.acos(2 * Math.random() - 1);
        const sp = 5 + Math.random() * 9;
        this.particles.push({
          x, y, z,
          vx: Math.sin(phi) * Math.cos(theta) * sp,
          vy: Math.cos(phi) * sp + 2,
          vz: Math.sin(phi) * Math.sin(theta) * sp,
          size: 0.36,
          color: col,
          life: 0.9 + Math.random() * 0.5,
          maxLife: 1.4
        });
      }
    }

    _spawnFloatingPop(x, y, z, text, cls = '') {
      const proj = this.engine.projectToScreen(x, y, z);
      if (!proj.visible) return;
      const el = document.createElement('div');
      el.className = 'floating-pop ' + cls;
      el.textContent = text;
      el.style.left = proj.x + 'px';
      el.style.top = proj.y + 'px';
      this.overlay.appendChild(el);
      setTimeout(() => el.remove(), 1150);
    }

    showToast(msg, type = '') {
      const box = document.getElementById('toastContainer');
      const el = document.createElement('div');
      el.className = 'toast ' + type;
      el.textContent = msg;
      box.appendChild(el);
      setTimeout(() => el.remove(), 3200);
    }

    // --- HUD Sync ---
    _updateHUD() {
      document.getElementById('cashValue').textContent = formatMoney(this.state.cash);
      document.getElementById('incomeValue').textContent = formatMoney(this.getEstimatedIncomePerSec()) + '/s';
      document.getElementById('rebirthBadge').textContent =
        `⭐ Renascimentos: ${this.state.rebirths} (${this.state.rebirths + 1}x)`;

      const total = window.TYCOON_ITEMS.length;
      const done = Object.keys(this.state.unlocked).length;
      const pct = Math.round((done / total) * 100);
      document.getElementById('progressText').textContent = `${pct}% (${done}/${total})`;
      document.getElementById('progressFill').style.width = pct + '%';

      const nextPad = this.getNextRecommendedPad();
      const goalEl = document.getElementById('nextGoalText');
      if (nextPad) {
        const priceStr = nextPad.cost === 0 ? 'GRÁTIS!' : formatMoney(nextPad.cost);
        const ready = this.state.cash >= nextPad.cost ? '✅ Pise agora: ' : '🎯 Próximo: ';
        goalEl.textContent = `${ready}${nextPad.icon} ${nextPad.name} (${priceStr})`;
      } else {
        goalEl.textContent = '🏆 TYCOON 100% COMPLETO! Clique em 👑 Renascer!';
      }

      // Rebirth Button
      const rbBtn = document.getElementById('rebirthBtn');
      rbBtn.classList.toggle('hidden', !this.state.unlocked.mega_rocket);

      // Wave UI
      const waveBtn = document.getElementById('waveBtn');
      const waveBanner = document.getElementById('waveBanner');
      waveBtn.classList.toggle('active', this.waveActive);
      document.getElementById('waveBtnLabel').textContent = this.waveActive
        ? `Onda ${this.state.wave} ⚡`
        : `Onda ${this.state.wave}`;

      if (this.waveActive) {
        const rem = this.enemies.filter((e) => !e.isFinalBoss).length + this.waveToSpawn;
        waveBanner.classList.remove('hidden');
        document.getElementById('waveBannerText').textContent =
          `🤖 ONDA ${this.state.wave} EM ANDAMENTO — Robôs restantes: ${rem}`;
      } else {
        waveBanner.classList.add('hidden');
      }

      // Sync Final Boss HUD
      this._updateBossHUD(this.getActiveFinalBoss());

      const petsBtnLbl = document.getElementById('petsBtnLabel');
      if (petsBtnLbl) {
        petsBtnLbl.textContent = `Pets (${(this.state.equippedPets || []).length}/12)`;
      }

      // Hotbar Slots
      const syncSlot = (id, unlocked, active) => {
        const el = document.getElementById(id);
        el.classList.toggle('locked', !unlocked);
        el.classList.toggle('unlocked', unlocked);
        el.classList.toggle('active', unlocked && active);
      };
      const w = this.getEquippedWeapon();
      const hasWeapon = !!this.state.unlocked.blaster_gear || w.id !== 'default';
      syncSlot('slotSpeed', !!this.state.unlocked.speed_coil, this.state.speedCoilOn);
      syncSlot('slotBlaster', hasWeapon, this.state.blasterOn || w.id !== 'default');
      syncSlot('slotGravity', !!this.state.unlocked.gravity_coil, this.state.gravityCoilOn);
      const wIcon = document.getElementById('slotWeaponIcon');
      const wName = document.getElementById('slotWeaponName');
      if (wIcon && wName) {
        wIcon.textContent = w.id === 'default' ? '🔫' : w.icon;
        wName.textContent = w.id === 'default' ? 'Blaster' : w.name.replace(/^[^\wÀ-ú]+\s*/, '').slice(0, 11);
      }
    }

    // --- Main Fixed-Safe Update Loop ---
    _loop(now) {
      const dt = Math.min(0.05, (now - this.lastFrame) / 1000);
      this.lastFrame = now;
      this.time += dt;

      this._update(dt);
      this._render();
      this._updateWorldLabels();

      requestAnimationFrame((t) => this._loop(t));
    }

    _update(dt) {
      // Camera Q/E keyboard rotation
      if (this.keys['KeyQ']) this.cam.yaw += 2.2 * dt;
      if (this.keys['KeyE']) this.cam.yaw -= 2.2 * dt;

      // Animate newly built items
      for (const k of Object.keys(this.buildAnim)) {
        if (this.buildAnim[k] < 1) {
          this.buildAnim[k] = Math.min(1, this.buildAnim[k] + dt * 2.3);
        }
      }

      this._updatePlayer(dt);
      this._updateDroppersAndCubes(dt);
      this._updatePadsAndCollectibles(dt);
      this._updateWaveAndTurrets(dt);
      this._updatePet(dt);
      this._updateParticlesAndLasers(dt);

      // Multiplayer Sync Update
      if (this.mp) {
        const p = this.player;
        this.mp.update(dt, {
          x: Number(p.x.toFixed(2)),
          y: Number(p.y.toFixed(2)),
          z: Number(p.z.toFixed(2)),
          yaw: Number(p.yaw.toFixed(2)),
          avatarId: this.state.avatarId,
          weaponId: this.state.equippedWeapon || 'default',
          pets: this.state.equippedPets || [],
          onGround: p.onGround,
          walkPhase: Number(p.walkPhase.toFixed(2)),
          armSwing: Number(p.armSwing.toFixed(2)),
          fireAnim: Number(p.fireAnim.toFixed(2)),
          speedCoil: !!(this.state.unlocked.speed_coil && this.state.speedCoilOn),
          gravityCoil: !!(this.state.unlocked.gravity_coil && this.state.gravityCoilOn),
          blaster: !!(this.state.unlocked.blaster_gear && this.state.blasterOn),
          rebirths: this.state.rebirths
        });
      }

      // Drift clouds gently
      for (const c of this.clouds) {
        c.x += c.speed * dt;
        if (c.x > 80) c.x = -80;
      }

      // Celebration Fireworks when Rocket unlocked
      if (this.state.unlocked.mega_rocket) {
        this.fireworkTimer -= dt;
        if (this.fireworkTimer <= 0) {
          this.fireworkTimer = 2.6 + Math.random() * 2.2;
          this._spawnFirework((Math.random() - 0.5) * 18, 22 + Math.random() * 7, (Math.random() - 0.5) * 16);
        }
      }

      // Auto-collector
      if (this.state.unlocked.auto_collect && this.state.pendingCash >= 1) {
        this.autoCollectTimer += dt;
        if (this.autoCollectTimer >= 0.85) {
          this.autoCollectTimer = 0;
          this._collectPendingCash(false);
        }
      }

      // Passive Rent Income from owned Houses & Purple Knight Castle
      this.passiveRentTimer += dt;
      if (this.passiveRentTimer >= 1.0) {
        this.passiveRentTimer -= 1.0;
        let rent = 0;
        const mult = this.getGlobalMultiplier();
        for (const item of window.TYCOON_ITEMS) {
          if (item.passiveIncome && this.state.unlocked[item.id]) {
            rent += item.passiveIncome * mult;
          }
        }
        if (rent > 0) {
          this.state.cash += rent;
          this._updateHUD();
        }
      }

      // Periodic autosave
      this.saveTimer += dt;
      if (this.saveTimer >= 5.0) {
        this.saveTimer = 0;
        this._saveState();
      }
    }

    _updatePlayer(dt) {
      const p = this.player;
      p.fireCooldown = Math.max(0, p.fireCooldown - dt);
      p.fireAnim = Math.max(0, p.fireAnim - dt);

      // Directional input relative to camera yaw
      let moveX = this.joyVec.x;
      let moveZ = this.joyVec.y;
      if (this.keys['KeyW'] || this.keys['ArrowUp']) moveZ -= 1;
      if (this.keys['KeyS'] || this.keys['ArrowDown']) moveZ += 1;
      if (this.keys['KeyA'] || this.keys['ArrowLeft']) moveX -= 1;
      if (this.keys['KeyD'] || this.keys['ArrowRight']) moveX += 1;

      const inputLen = Math.hypot(moveX, moveZ);
      const hasSpeed = this.state.unlocked.speed_coil && this.state.speedCoilOn;
      const skinSpeed = this.getAvatarPreset().speedBonus || 1.0;
      const sprint = this.keys['ShiftLeft'] || this.keys['ShiftRight'] ? 1.2 : 1.0;
      const moveSpeed = (hasSpeed ? 17.2 : 10.6) * sprint * skinSpeed;

      if (inputLen > 0.05) {
        moveX /= Math.max(1, inputLen);
        moveZ /= Math.max(1, inputLen);
        const cy = Math.cos(this.cam.yaw);
        const sy = Math.sin(this.cam.yaw);
        const wx = moveX * cy + moveZ * sy;
        const wz = -moveX * sy + moveZ * cy;

        p.vx = wx * moveSpeed;
        p.vz = wz * moveSpeed;

        // Smooth rotate avatar toward walk direction
        const targetYaw = Math.atan2(wx, wz);
        let diff = targetYaw - p.yaw;
        while (diff > Math.PI) diff -= Math.PI * 2;
        while (diff < -Math.PI) diff += Math.PI * 2;
        p.yaw += diff * Math.min(1, dt * 13);

        p.walkPhase += dt * (hasSpeed ? 15 : 10.5);
        p.armSwing = Math.min(1, p.armSwing + dt * 8);
      } else {
        p.vx *= Math.pow(0.001, dt);
        p.vz *= Math.pow(0.001, dt);
        p.armSwing = Math.max(0, p.armSwing - dt * 8);
      }

      // Gravity
      const superJ = this.state.unlocked.gravity_coil && this.state.gravityCoilOn;
      const grav = superJ ? 30.0 : 35.0;
      p.vy -= grav * dt;

      const rad = 0.62;
      const stepHeight = 0.95;

      // Move X & resolve walls
      p.x += p.vx * dt;
      for (const c of this.colliders) {
        if (p.y + 3.0 <= c.minY || p.y >= c.maxY - 0.05) continue;
        if (c.maxY - p.y <= stepHeight && !c.isWall) continue;
        if (p.x + rad > c.minX && p.x - rad < c.maxX && p.z + rad > c.minZ && p.z - rad < c.maxZ) {
          if (p.vx > 0) p.x = c.minX - rad;
          else if (p.vx < 0) p.x = c.maxX + rad;
          p.vx = 0;
        }
      }

      // Move Z & resolve walls
      p.z += p.vz * dt;
      for (const c of this.colliders) {
        if (p.y + 3.0 <= c.minY || p.y >= c.maxY - 0.05) continue;
        if (c.maxY - p.y <= stepHeight && !c.isWall) continue;
        if (p.x + rad > c.minX && p.x - rad < c.maxX && p.z + rad > c.minZ && p.z - rad < c.maxZ) {
          if (p.vz > 0) p.z = c.minZ - rad;
          else if (p.vz < 0) p.z = c.maxZ + rad;
          p.vz = 0;
        }
      }

      // Move Y & resolve ground / floors / stairs
      const prevY = p.y;
      p.y += p.vy * dt;
      let groundY = 0; // World baseplate at y = 0

      // Only stand on world baseplate within world bounds
      if (Math.abs(p.x) > 74 || Math.abs(p.z) > 74) {
        groundY = -100;
      }

      for (const c of this.colliders) {
        if (p.x + rad > c.minX && p.x - rad < c.maxX && p.z + rad > c.minZ && p.z - rad < c.maxZ) {
          // Step up or land on top
          if (p.vy <= 0 && prevY + stepHeight >= c.maxY && p.y <= c.maxY + 0.05) {
            if (c.maxY > groundY) groundY = c.maxY;
          } else if (p.vy > 0 && prevY + 3.0 <= c.minY + 0.15 && p.y + 3.0 > c.minY) {
            // Ceiling bump
            p.y = c.minY - 3.0;
            p.vy = 0;
          }
        }
      }

      if (p.y <= groundY) {
        p.y = groundY;
        p.vy = 0;
        p.onGround = true;
        p.coyote = 0.12;
        p.jumpsLeft = superJ ? 1 : 0;
      } else {
        p.onGround = false;
        p.coyote = Math.max(0, p.coyote - dt);
      }

      // Jump Pads!
      if (this.state.unlocked.second_floor) {
        // Jump Pad 1 (Ground -> 2nd Floor)
        if (Math.abs(p.x - 2.2) < 1.3 && Math.abs(p.z - (-8.5)) < 1.3 && Math.abs(p.y - 0.25) < 0.7 && p.vy <= 2) {
          p.vy = 23.5;
          p.vx = -4.5;
          p.onGround = false;
          SFX.playBounce();
          this._spawnBurst(2.2, 0.8, -8.5, '#38ff8c', 16);
        }
      }
      // 🛗 Skyscraper Elevator (step into the glass shaft at x 4.2..6.4, z -24.6..-22.6 to go up a floor!)
      this.towerElevCd = Math.max(0, this.towerElevCd - dt);
      const towerN = this._towerFloorsBuilt();
      const inShaft = towerN >= 2 && p.x > 4.2 && p.x < 6.4 && p.z > -24.6 && p.z < -22.6 && p.onGround;
      if (inShaft && !this.inTowerElev && this.towerElevCd <= 0) {
        const curK = clamp(Math.round((p.y - 0.3) / 6.0) + 1, 1, 7);
        const nextK = curK < towerN ? curK + 1 : 1;
        p.y = this._towerFloorY(nextK) + 0.05;
        p.vy = 0;
        p.x = 5.3;
        p.z = -25.6;
        this.towerElevCd = 0.8;
        SFX.playUpgrade();
        this._spawnBurst(p.x, p.y + 1.5, p.z, '#ffd740', 18);
        this.showToast(nextK === 7 ? '🛗👑 Elevador: 7º ANDAR — COBERTURA VIP!' : `🛗 Elevador: ${nextK === 1 ? 'Térreo' : nextK + 'º Andar'}`, nextK === 7 ? 'gold' : '');
      }
      this.inTowerElev = inShaft;

      if (this.state.unlocked.roof_helipad) {
        // Jump Pad 2 (2nd Floor -> Roof)
        if (Math.abs(p.x - 9.4) < 1.3 && Math.abs(p.z - (-9.2)) < 1.3 && Math.abs(p.y - 7.25) < 0.7 && p.vy <= 2) {
          p.vy = 23.8;
          p.vx = -4.8;
          p.onGround = false;
          SFX.playBounce();
          this._spawnBurst(9.4, 7.8, -9.2, '#40e0ff', 16);
        }
      }

      // World void safety respawn
      if (p.y < -15) {
        this.teleportHome();
        this.showToast('☁️ Você caiu do mapa e voltou para a base!');
      }

      // Clamp world boundaries softly
      p.x = clamp(p.x, -68, 68);
      p.z = clamp(p.z, -68, 68);

      // Smooth third-person camera follow
      const lerp = 1 - Math.exp(-10 * dt);
      this.cam.targetX += (p.x - this.cam.targetX) * lerp;
      this.cam.targetY += (p.y + 2.6 - this.cam.targetY) * lerp;
      this.cam.targetZ += (p.z - this.cam.targetZ) * lerp;
    }

    _updateDroppersAndCubes(dt) {
      const mult = this.getGlobalMultiplier();

      // Spawn new cubes from unlocked droppers
      for (const d of window.DROPPERS) {
        if (!this.state.unlocked[d.itemId]) continue;
        this.dropperTimers[d.itemId] = (this.dropperTimers[d.itemId] || 0) + dt;
        if (this.dropperTimers[d.itemId] >= d.interval) {
          this.dropperTimers[d.itemId] = 0;
          if (this.cubes.length < 48) {
            this.cubes.push({
              floor: d.floor,
              x: d.x + (Math.random() - 0.5) * 0.45,
              y: d.y,
              z: d.z,
              vy: 0,
              size: 0.72,
              value: d.value,
              color: d.color,
              mat: d.mat,
              up1: false,
              up2: false,
              up3: false,
              rot: Math.random() * 6.28
            });
          }
        }
      }

      // Move cubes along conveyors & apply upgraders
      for (let i = this.cubes.length - 1; i >= 0; i--) {
        const c = this.cubes[i];
        const beltY = (c.floor === 1 ? 1.15 : 8.15) + c.size * 0.5;
        if (c.y > beltY) {
          c.vy -= 22 * dt;
          c.y = Math.max(beltY, c.y + c.vy * dt);
        } else {
          c.y = beltY;
          c.z += 3.85 * dt;
          c.rot += dt * 0.9;
        }

        if (c.floor === 1) {
          // Upgrader 1 (Laser 2x at z = 0.8)
          if (this.state.unlocked.upgrader_1 && !c.up1 && c.z >= 0.8) {
            c.up1 = true;
            c.value *= 2;
            c.color = '#00f5ff';
            c.mat = MAT.NEON;
            c.size = 0.82;
            SFX.playUpgrade();
            this._spawnBurst(c.x, c.y + 0.4, c.z, '#00f5ff', 4);
          }
          // Upgrader 2 (Plasma 3x at z = 3.6)
          if (this.state.unlocked.upgrader_2 && !c.up2 && c.z >= 3.6) {
            c.up2 = true;
            c.value *= 3;
            c.color = '#ff9f1a';
            c.mat = MAT.NEON;
            c.size = 0.94;
            SFX.playUpgrade();
            this._spawnBurst(c.x, c.y + 0.4, c.z, '#ff9f1a', 5);
          }
          // Collector 1 (z >= 6.8)
          if (c.z >= 6.8) {
            this.state.pendingCash += c.value * mult;
            this._spawnBurst(c.x, c.y + 0.3, 7.0, '#48ff9b', 4);
            this.cubes.splice(i, 1);
          }
        } else {
          // Floor 2 Galactic Portal Upgrader (4x at z = 2.4)
          if (this.state.unlocked.floor2_upgrader && !c.up3 && c.z >= 2.4) {
            c.up3 = true;
            c.value *= 4;
            c.color = '#ffffff';
            c.mat = MAT.RAINBOW;
            c.size = 1.02;
            SFX.playUpgrade();
            this._spawnBurst(c.x, c.y + 0.4, c.z, '#d980fa', 5);
          }
          // Collector 2 (z >= 6.8)
          if (c.z >= 6.8) {
            this.state.pendingCash += c.value * mult;
            this._spawnBurst(c.x, c.y + 0.3, 7.0, '#d980fa', 5);
            this.cubes.splice(i, 1);
          }
        }
      }
    }

    _updatePadsAndCollectibles(dt) {
      const p = this.player;
      this.padCooldown = Math.max(0, this.padCooldown - dt);
      this.morphCooldown = Math.max(0, this.morphCooldown - dt);
      this.caveChestCooldown = Math.max(0, this.caveChestCooldown - dt);
      this.caveAltarCooldown = Math.max(0, this.caveAltarCooldown - dt);
      this.secretPortalCooldown = Math.max(0, this.secretPortalCooldown - dt);
      this.eggStationCooldown = Math.max(0, this.eggStationCooldown - dt);

      // Secret Boss Portal deep inside the Rocky Cave (-48, 0, -0.8) -> Awakens a random Secret/Legend Boss!
      if (this.secretPortalCooldown <= 0 && Math.hypot(p.x - (-48), p.z - (-0.8)) < 1.8 && p.y < 1.8) {
        this.secretPortalCooldown = 5.0;
        const secretIds = [
          'secret_void', 'secret_dragon', 'secret_eclipse', 'secret_icon', 'secret_goat',
          'secret_hyper', 'secret_adm', 'secret_cr7',
          'boss_beckham', 'boss_messi', 'boss_neymar', 'boss_pele', 'boss_ronaldinho', 'boss_mbappe'
        ];
        const pick = secretIds[Math.floor(Math.random() * secretIds.length)];
        this.spawnFinalBoss(pick, false);
      }

      // 3D Egg Hatcher Station across the road (x = 0, z = 28.2) -> Opens Pets & Egg Modal!
      if (this.eggStationCooldown <= 0 && Math.hypot(p.x - 0, p.z - 28.2) < 2.2 && p.y < 1.8) {
        this.eggStationCooldown = 3.5;
        SFX.playCoin();
        this._renderPetsModal();
        this._openModal('petsModal');
      }

      // Secret Cave Treasure Chest (-48, 0, 1.5) -> +$500*mult + 5% FREE Rare Weapon Drop!
      if (this.caveChestCooldown <= 0 && Math.hypot(p.x - (-48), p.z - 1.5) < 2.2 && p.y < 1.8) {
        this.caveChestCooldown = 35;
        const mult = this.getGlobalMultiplier();
        const goldAmt = Math.round(500 * mult);
        this.state.cash += goldAmt;
        SFX.playRebirth();
        this._spawnBurst(-48, 1.8, 1.5, '#38e8ff', 26);
        this._spawnFloatingPop(-48, 2.9, 1.5, '+' + formatMoney(goldAmt), 'gold');
        // 5% chance to drop Crystal Hammer (or any locked rare weapon) for FREE!
        const lockedWeapons = window.RARE_WEAPONS.filter((rw) => !this.isWeaponUnlocked(rw));
        if (lockedWeapons.length > 0 && Math.random() * 100 < 5) {
          const dropW = lockedWeapons.find((rw) => rw.id === 'crystal_hammer') || lockedWeapons[0];
          this.state.unlockedWeapons[dropW.id] = true;
          this.state.equippedWeapon = dropW.id;
          this.state.blasterOn = true;
          this._spawnFirework(-48, 9, 1.5);
          this.showToast(`💎🔥 TESOURO DA CAVERNA (5%)!! Você achou: ${dropW.name}!`, 'gold');
        } else {
          this.showToast(`🪨 Baú da Caverna Secreta! +${formatMoney(goldAmt)}!`, 'gold');
        }
        this._saveState();
        this._updateHUD();
      }

      // Secret Cave Weapons Pedestal (-48, 0, 6.2) -> Opens 9 Rare Weapons Arsenal!
      if (this.caveAltarCooldown <= 0 && Math.hypot(p.x - (-48), p.z - 6.2) < 1.6 && p.y < 1.5) {
        this.caveAltarCooldown = 3.5;
        SFX.playCoin();
        this._renderWeaponsGrid();
        this._openModal('weaponsModal');
      }

      // Step on Purple Knight Morph Pad (-33.5, 0, 11.0)
      if (this.morphCooldown <= 0 && Math.hypot(p.x - (-33.5), p.z - 11.0) < 1.55 && p.y < 1.2) {
        this.morphCooldown = 1.6;
        if (this.state.avatarId !== 'knight') {
          this.state.avatarId = 'knight';
          SFX.playRebirth();
          this._spawnBurst(-33.5, 1.8, 11.0, '#c56cf0', 24);
          this._spawnFloatingPop(-33.5, 2.8, 11.0, '⚔️ CAVALEIRO ROXO!', 'gold');
          this.showToast('⚔️ Você vestiu a Armadura do Cavaleiro Roxo! Aperte F ou Clique para atacar!', 'gold');
          this._renderAvatarGrid();
          this._updateHUD();
          this._saveState();
        } else {
          SFX.playCoin();
          this._spawnBurst(-33.5, 1.8, 11.0, '#ffd43b', 10);
        }
      }

      // Step on Cash Collector Pad (-1.8, 0.25, 7.5)
      if (this.state.unlocked.starter_dropper) {
        if (Math.hypot(p.x - (-1.8), p.z - 7.5) < 1.55 && Math.abs(p.y - 0.25) < 1.2) {
          if (this.state.pendingCash >= 1) {
            this._collectPendingCash(true);
          }
        }
      }

      // Step on Unlockable Tycoon Pads
      if (this.padCooldown <= 0) {
        for (const item of window.TYCOON_ITEMS) {
          if (!this.isItemAvailable(item)) continue;
          const [px, py, pz] = item.pad;
          if (Math.hypot(p.x - px, p.z - pz) < 1.45 && Math.abs(p.y - py) < 1.2) {
            this.padCooldown = 0.45;
            this._tryBuyPad(item);
            break;
          }
        }
      }

      // Obby Coins, Treasure Chest & Live Speedrun Timer!
      const mult = this.getGlobalMultiplier();
      const firstOb = this.obbies[0];
      const lastOb = this.obbies[this.obbies.length - 1];

      // Start Obby timer when stepping onto Platform 1 (or jumping up onto Obby!)
      if (firstOb && Math.hypot(p.x - firstOb.x, p.z - firstOb.z) < 2.2 && Math.abs(p.y - firstOb.y) < 1.2) {
        if (!this.obbyRun.active) {
          this.obbyRun.active = true;
          this.obbyRun.elapsed = 0;
          this.obbyRun.finishFlash = 0;
          SFX.playCoin();
        }
      }

      if (this.obbyRun.active) {
        this.obbyRun.elapsed += dt;
        // Reached the top Golden Treasure Island -> Finish Run!
        if (lastOb && Math.hypot(p.x - lastOb.x, p.z - lastOb.z) < 2.9 && Math.abs(p.y - lastOb.y) < 1.5) {
          const finalSec = this.obbyRun.elapsed;
          this.obbyRun.active = false;
          this.obbyRun.finishFlash = 4.5;
          const isRecord = !this.state.bestObbyTime || finalSec < this.state.bestObbyTime;
          if (isRecord) this.state.bestObbyTime = Number(finalSec.toFixed(2));
          const speedBonus = finalSec <= 15 ? Math.round(150 * mult) : Math.round(60 * mult);
          this.state.cash += speedBonus;
          SFX.playRebirth();
          this._spawnFirework(lastOb.x, lastOb.y + 5, lastOb.z);
          this.showToast(
            `⏱️ MINI-OBBY em ${finalSec.toFixed(1)}s! ${isRecord ? '🏆 NOVO RECORDE! ' : ''}+${formatMoney(speedBonus)}!`,
            'gold'
          );
          this._saveState();
          this._updateHUD();
        } else if (p.onGround && p.y <= 0.35 && this.obbyRun.elapsed > 0.6) {
          // Fell back to grass ground -> cancel run cleanly
          this.obbyRun.active = false;
          this.obbyRun.elapsed = 0;
        }
      } else if (this.obbyRun.finishFlash > 0) {
        this.obbyRun.finishFlash = Math.max(0, this.obbyRun.finishFlash - dt);
      }

      // Sync Mini-Obby Timer + Real Clock HUD
      const obHud = document.getElementById('obbyTimerHud');
      if (obHud) {
        const nearObby = p.x > 13.5 && p.z < 14 && p.z > -20;
        const showHud = this.obbyRun.active || this.obbyRun.finishFlash > 0 || nearObby;
        obHud.classList.toggle('hidden', !showHud);
        if (showHud) {
          const t = this.obbyRun.elapsed;
          const mins = String(Math.floor(t / 60)).padStart(2, '0');
          const secs = (t % 60).toFixed(1).padStart(4, '0');
          document.getElementById('obbyTimerText').textContent = this.obbyRun.active
            ? `⏱️ MINI-OBBY: ${mins}:${secs}`
            : (this.obbyRun.finishFlash > 0 ? `🏁 TEMPO FINAL: ${mins}:${secs}` : '⏱️ MINI-OBBY: Pise na 1ª plataforma!');
          document.getElementById('obbyRecordText').textContent = this.state.bestObbyTime
            ? `🏆 Recorde: ${this.state.bestObbyTime.toFixed(1)}s`
            : '🏆 Recorde: --';
          const nowD = new Date();
          const hh = String(nowD.getHours()).padStart(2, '0');
          const mm = String(nowD.getMinutes()).padStart(2, '0');
          const ss = String(nowD.getSeconds()).padStart(2, '0');
          document.getElementById('obbyClockText').textContent = `🕒 ${hh}:${mm}:${ss}`;
        }
      }

      for (const ob of this.obbies) {
        if (ob.collected) {
          ob.respawnTimer -= dt;
          if (ob.respawnTimer <= 0) ob.collected = false;
          continue;
        }
        if (ob.coin || ob.chest) {
          const dist = Math.hypot(p.x - ob.x, p.z - ob.z);
          if (dist < (ob.chest ? 2.1 : 1.5) && Math.abs(p.y - ob.y) < 1.8) {
            ob.collected = true;
            ob.respawnTimer = ob.chest ? 40 : 25;
            const bonus = Math.round((ob.chest ? 100 : 15) * mult);
            this.state.cash += bonus;
            if (ob.chest) {
              SFX.playRebirth();
              this._spawnBurst(ob.x, ob.y + 1.2, ob.z, '#ffd43b', 28);
              this.showToast(`🎁 BAÚ DO TESOURO DO OBBY! +${formatMoney(bonus)}!`, 'gold');
            } else {
              SFX.playCoin();
              this._spawnBurst(ob.x, ob.y + 1.2, ob.z, '#ffd43b', 10);
            }
            this._spawnFloatingPop(ob.x, ob.y + 2.2, ob.z, '+' + formatMoney(bonus), 'gold');
            this._updateHUD();
          }
        }
      }
    }

    _updateWaveAndTurrets(dt) {
      // Spawn wave enemies
      if (this.waveActive && this.waveToSpawn > 0) {
        this.waveSpawnTimer -= dt;
        if (this.waveSpawnTimer <= 0) {
          this.waveToSpawn--;
          const isBoss = this.waveToSpawn === 0 && (this.state.wave % 2 === 0);
          if (this.waveToSpawn === 0 && (this.state.wave % 3 === 0) && !this.getActiveFinalBoss()) {
            const cycleIds = ['shadow', 'volcano', 'glacial'];
            const pickId = cycleIds[(Math.floor(this.state.wave / 3) - 1) % cycleIds.length];
            this.spawnFinalBoss(pickId, false);
          } else {
            this._spawnEnemy(isBoss);
          }
          this.waveSpawnTimer = 1.15;
          this._updateHUD();
        }
      }

      this.turretStun = Math.max(0, this.turretStun - dt);
      this.screenShake = Math.max(0, this.screenShake - dt);

      // Move enemies & run Final Boss special abilities
      for (let i = this.enemies.length - 1; i >= 0; i--) {
        const e = this.enemies[i];
        e.hitFlash = Math.max(0, e.hitFlash - dt);
        e.slowTimer = Math.max(0, (e.slowTimer || 0) - dt);
        const slowMul = e.slowTimer > 0 ? 0.45 : 1.0;
        e.phase += dt * (e.isFinalBoss ? 4.8 : 7.5) * slowMul;

        if (e.isFinalBoss) {
          this._updateFinalBoss(e, dt);
          continue;
        }

        const targetX = 0;
        const targetZ = Math.abs(e.x) > 2.2 ? 20.0 : 14.3;
        const dx = targetX - e.x;
        const dz = targetZ - e.z;
        const dist = Math.hypot(dx, dz);

        if (dist > 0.45) {
          e.x += (dx / dist) * e.speed * slowMul * dt;
          e.z += (dz / dist) * e.speed * slowMul * dt;
          e.yaw = Math.atan2(dx, dz);
        } else {
          e.yaw = Math.PI;
          // Reached the Laser Door / Entrance
          if (this.state.unlocked.laser_door) {
            e.hp -= 28 * dt;
            if (Math.random() < dt * 7) {
              this._spawnBurst(e.x, 1.8, 13.8, '#00f5ff', 3);
            }
            if (e.hp <= 0) {
              this._damageEnemy(e, 999);
              continue;
            }
          } else {
            e.gateHits += dt;
            if (e.gateHits > 2.0) {
              this._spawnBurst(e.x, 1.5, e.z, '#ff6b6b', 10);
              this.enemies.splice(i, 1);
            }
          }
        }
      }

      this._updateBossHazards(dt);

      // Wave complete check (regular wave enemies cleared)
      const regularEnemiesLeft = this.enemies.filter((e) => !e.isFinalBoss).length;
      if (this.waveActive && this.waveToSpawn === 0 && regularEnemiesLeft === 0) {
        this.waveActive = false;
        const clearBonus = Math.round(120 * this.state.wave * this.getGlobalMultiplier());
        this.state.cash += clearBonus;
        SFX.playRebirth();
        this.showToast(`🏆 ONDA ${this.state.wave} VENCIDA! Bônus +${formatMoney(clearBonus)}!`, 'gold');
        this.state.wave += 1;
        this._saveState();
        this._updateHUD();
      }

      // Automated Turrets targeting & firing (paused briefly if stunned by Boss Shadow Slam!)
      const runTurret = (key, unlocked, tx, ty, tz, range, cdTime, dmg, color) => {
        if (!unlocked) return;
        const tur = this.turrets[key];
        tur.cd = Math.max(0, tur.cd - dt);
        if (this.turretStun > 0) {
          if (Math.random() < dt * 8) this._spawnBurst(tx, ty + 0.5, tz, '#c77dff', 1);
          return;
        }
        let nearest = null;
        let bestD = range;
        for (const e of this.enemies) {
          const d = Math.hypot(e.x - tx, e.z - tz);
          if (d < bestD) {
            bestD = d;
            nearest = e;
          }
        }
        if (nearest) {
          tur.yaw = Math.atan2(nearest.x - tx, nearest.z - tz);
          if (tur.cd <= 0) {
            tur.cd = cdTime;
            this.lasers.push({
              x1: tx, y1: ty, z1: tz,
              x2: nearest.x, y2: nearest.y + 1.5 * nearest.scale, z2: nearest.z,
              color, thickness: key === 'super' ? 0.3 : 0.18,
              life: 0.13, maxLife: 0.13
            });
            SFX.playLaser(key === 'super' ? 0.72 : 1.0);
            this._damageEnemy(nearest, dmg);
          }
        } else {
          tur.yaw = Math.sin(this.time * 0.8 + (key === 'right' ? 2 : 0)) * 0.55;
        }
      };

      runTurret('left',  this.state.unlocked.turret_left,  -11.5, 4.9, 14.8, 36, 0.55, 28, '#00f5ff');
      runTurret('right', this.state.unlocked.turret_right,  11.5, 4.9, 14.8, 36, 0.55, 28, '#ff4757');
      runTurret('super', this.state.unlocked.super_turret,   0.0, 9.5, 12.6, 46, 0.30, 52, '#d980fa');

      // NPC Purple Knight Guardian defends the neighborhood when enemies approach (and even stronger if Castle owned!)
      const kn = this.turrets.knight;
      kn.cd = Math.max(0, kn.cd - dt);
      kn.swing = Math.max(0, kn.swing - dt);
      const knRange = this.state.unlocked.knight_castle ? 44 : 22;
      let knTarget = null;
      let knBest = knRange;
      for (const e of this.enemies) {
        const d = Math.hypot(e.x - (-26.2), e.z - 11.0);
        if (d < knBest) {
          knBest = d;
          knTarget = e;
        }
      }
      if (knTarget) {
        kn.yaw = Math.atan2(knTarget.x - (-26.2), knTarget.z - 11.0);
        if (kn.cd <= 0) {
          kn.cd = this.state.unlocked.knight_castle ? 0.58 : 0.95;
          kn.swing = 0.28;
          this.lasers.push({
            x1: -26.2, y1: 2.3, z1: 11.0,
            x2: knTarget.x, y2: knTarget.y + 1.5 * knTarget.scale, z2: knTarget.z,
            color: '#c56cf0', thickness: 0.32, life: 0.16, maxLife: 0.16
          });
          SFX.playLaser(0.68);
          this._damageEnemy(knTarget, this.state.unlocked.knight_castle ? 45 : 22);
        }
      } else {
        kn.yaw = 0.15 * Math.sin(this.time * 1.1);
      }
    }

    // --- Final Boss Patrol & 4 Unique Abilities AI (Supports Shadow, Volcano, and Glacial Bosses!) ---
    _updateFinalBoss(boss, dt) {
      const cfg = boss.bossCfg || window.BOSS_TYPES[0];
      const bType = boss.bossType || 'shadow';
      boss.shieldTimer = Math.max(0, boss.shieldTimer - dt);

      // Ambient themed embers rising from Boss
      if (Math.random() < dt * 8) {
        this._spawnBurst(
          boss.x + (Math.random() - 0.5) * 3.4,
          1.2 + Math.random() * 5.0,
          boss.z + (Math.random() - 0.5) * 2.2,
          cfg.themeCol, 1
        );
      }

      // Shadow / Magma / Ice Dash movement
      const slowMul = (boss.slowTimer || 0) > 0 ? 0.55 : 1.0;
      if (boss.dashTimer > 0) {
        boss.dashTimer -= dt;
        boss.x = clamp(boss.x + boss.dashVx * dt, -14, 14);
        boss.z = clamp(boss.z + boss.dashVz * dt, 16.5, 22.8);
        if (Math.random() < dt * 22) {
          this._spawnBurst(boss.x, 2.8, boss.z, cfg.themeCol, 2);
        }
      } else if (!boss.casting) {
        boss.x += boss.patrolDir * boss.speed * slowMul * dt;
        if (boss.x > 11.5) boss.patrolDir = -1;
        if (boss.x < -11.5) boss.patrolDir = 1;
        const targetZ = 19.6 + Math.sin(this.time * 0.9) * 1.8;
        boss.z += (targetZ - boss.z) * Math.min(1, dt * 2);
      }

      boss.yaw = Math.atan2(this.player.x - boss.x, this.player.z - boss.z);

      if (boss.casting) {
        boss.casting.timer -= dt;
        if (boss.casting.timer <= 0) {
          this._executeBossAbility(boss, boss.casting.type);
          boss.casting = null;
          boss.abilityCd = bType === 'glacial' ? 4.0 : 4.3;
          boss.castStatusText = boss.shieldTimer > 0
            ? `🛡️ BARREIRA ${bType === 'volcano' ? 'SOLAR' : (bType === 'glacial' ? 'GLACIAL' : 'SOMBRIA')} ATIVA! (-65% dano)`
            : `⚡ ${cfg.desc}`;
          this._updateBossHUD(boss);
        }
      } else {
        boss.abilityCd -= dt;
        if (boss.abilityCd <= 0) {
          const abilities = ['slam', 'meteors', 'shield', 'summon'];
          const nextType = abilities[boss.abilityCycle % abilities.length];
          boss.abilityCycle++;
          const castDur = nextType === 'slam' ? 0.85 : (nextType === 'shield' ? 0.6 : 0.75);
          boss.casting = { type: nextType, timer: castDur, maxTimer: castDur };

          const legendCast = {
            boss_beckham: {
              slam: '⚽ DAVID BECKHAM: FALTA CURVADA SÊXTUPLA! (Pule com Espaço!)',
              meteors: '✨ BECKHAM: CHUVA DE 22 BOLAS COM EFEITO!',
              shield: '🛡️ BECKHAM: ESCUDO #23 + ARRANCADA GALÁCTICA!',
              summon: '⚽ BECKHAM: CONVOCANDO 6 GALÁCTICOS!'
            },
            boss_messi: {
              slam: '🐐 LIONEL MESSI: DRIBLE RELÂMPAGO SÊXTUPLO! (Pule com Espaço!)',
              meteors: '🏆 MESSI: CHUVA DE 26 BOLAS DA COPA!',
              shield: '👑 MESSI: BARREIRA 8x BOLA DE OURO + DRIBLE!',
              summon: '🇦🇷 MESSI: CONVOCANDO 6 CRAQUES ALBICELESTES!'
            },
            boss_neymar: {
              slam: '🇧🇷 NEYMAR JR: CARRETILHA SÊXTUPLA BR! (Pule com Espaço!)',
              meteors: '⚡ NEYMAR: 24 CHUTES CANARINHOS DO BRASIL!',
              shield: '🇧🇷 NEYMAR: ESCUDO JOGA BONITO + DRIBLE VELOZ!',
              summon: '🇧🇷 NEYMAR: CONVOCANDO 6 DRIBLADORES BR!'
            },
            boss_pele: {
              slam: '👑 REI PELÉ: GOL DE PLACA SÊXTUPLO! (Pule com Espaço!)',
              meteors: '👑 PELÉ: 28 BOLAS TRICAMPEÃS DO REI!',
              shield: '👑 PELÉ: COROA DO REI + VELOCIDADE REAL!',
              summon: '👑 PELÉ: CONVOCANDO 6 LENDAS ETERNAS!'
            },
            boss_ronaldinho: {
              slam: '🧙‍♂️ RONALDINHO: ELÁSTICO MÁGICO SÊXTUPLO! (Pule com Espaço!)',
              meteors: '✨ O BRUXO: 25 BOLAS ENCANTADAS ARCO-ÍRIS!',
              shield: '🧙‍♂️ O BRUXO: ESCUDO DE MAGIA + TELEPORTE!',
              summon: '🧙‍♂️ O BRUXO: CONVOCANDO 6 MAGOS DO DRIBLE!'
            },
            boss_mbappe: {
              slam: '⚡ MBAPPÉ: ARRANCADA SUPERSÔNICA SÊXTUPLA! (Pule com Espaço!)',
              meteors: '🚀 MBAPPÉ: 26 MÍSSEIS TURBO VELOCIDADE LUZ!',
              shield: '⚡ MBAPPÉ: ESCUDO TURBO + SPRINT VEL. 44!',
              summon: '🐢 MBAPPÉ: CONVOCANDO 6 VELOCISTAS TURBO!'
            }
          }[bType];

          if (legendCast) {
            boss.castStatusText = legendCast[nextType];
          } else if (nextType === 'slam') {
            boss.castStatusText = bType === 'secret_cr7'
              ? '⚽ GRITO SIIIUUU!! ONDA DE ESTÁDIO SÊXTUPLA! (Pule com Espaço!)'
              : (bType === 'secret_adm'
                ? '🛡️ COMANDO :explode — ONDA BAN SÊXTUPLA! (Pule com Espaço!)'
                : (bType === 'secret_hyper'
                  ? '⚡ CONJURANDO: ONDA HIPER QUÍNTUPLA OVERDRIVE! (Pule com Espaço!)'
                  : (bType === 'secret_goat'
                    ? '🐐 CONJURANDO: BÉÉÉ SÔNICO TRIPLO! (Pule com Espaço!)'
                    : (bType === 'secret_icon'
                      ? '💠 CONJURANDO: EXPLOSÃO ICON QUÁDRUPLA! (Pule com Espaço!)'
                      : (bType === 'secret_eclipse'
                        ? '☀️ CONJURANDO: EXPLOSÃO ECLIPSE TRIPLA! (Pule com Espaço!)'
                        : (bType === 'secret_dragon'
                          ? '⚡ CONJURANDO: TEMPESTADE DE RAIOS DUPLA! (Pule com Espaço!)'
                          : (bType === 'secret_void'
                            ? '🌌 CONJURANDO: SUPERNOVA DUPLA DO CAOS! (Pule com Espaço!)'
                            : (bType === 'volcano'
                              ? '🌋 CONJURANDO: ERUPÇÃO VULCÂNICA! (Pule com Espaço!)'
                              : (bType === 'glacial' ? '❄️ CONJURANDO: EXPLOSÃO GLACIAL! (Pule com Espaço!)' : '💥 CONJURANDO: ONDA DE CHOQUE SOMBRIA! (Pule com Espaço!)')))))))));
          } else if (nextType === 'meteors') {
            boss.castStatusText = bType === 'secret_cr7'
              ? '⚽ CHUTE DE BICICLETA! CHUVA DE 25 BOLAS DE OURO CR7!'
              : (bType === 'secret_adm'
                ? '🔨 COMANDO :meteor 24 — CHUVA DE 24 MARTELOS BAN!'
                : (bType === 'secret_hyper'
                  ? '⚡ CONJURANDO: APOCALIPSE DE 20 METEOROS PLASMA HIPER!'
                  : (bType === 'secret_goat'
                    ? '🔔 CONJURANDO: 15 METEOROS DOURADOS DA CABRA!'
                    : (bType === 'secret_icon'
                      ? '💎 CONJURANDO: 18 METEOROS DIAMANTE ICON!'
                      : (bType === 'secret_eclipse'
                        ? '🌑 CONJURANDO: 14 COMETAS SOLARES & LUNARES!'
                        : (bType === 'secret_dragon'
                          ? '🌩️ CONJURANDO: CHUVA DE 12 RAIOS CELESTIAIS!'
                          : (bType === 'secret_void'
                            ? '☄️ CONJURANDO: APOCALIPSE DE 10 METEOROS CÓSMICOS!'
                            : (bType === 'volcano'
                              ? '🔥 CONJURANDO: TEMPESTADE DE 7 BOLAS DE FOGO!'
                              : (bType === 'glacial' ? '🧊 CONJURANDO: CHUVA DE 8 ESTALACTITES DE GELO!' : '☄️ CONJURANDO: CHUVA DE METEOROS ESPECTRAIS!')))))))));
          } else if (nextType === 'shield') {
            boss.castStatusText = bType === 'secret_cr7'
              ? '👑 AURA 5x BOLA DE OURO + ARRANCADA SUPERSÔNICA CR7!'
              : (bType === 'secret_adm'
                ? '🛡️ COMANDO :godmode + :tp — BARREIRA ADM SUPREMA!'
                : (bType === 'secret_hyper'
                  ? '⚡ ATIVANDO: BARREIRA HIPER + INVESTIDA VELOCIDADE DA LUZ!'
                  : (bType === 'secret_goat'
                    ? '🐐 ATIVANDO: ESCUDO GOAT + CABEÇADA SUPERSÔNICA!'
                    : (bType === 'secret_icon'
                      ? '💠 ATIVANDO: BARREIRA DIAMANTE ICON + TELEPORTE!'
                      : (bType === 'secret_eclipse'
                        ? '👑 ATIVANDO: BARREIRA DIVINA ECLIPSE + TELEPORTE!'
                        : (bType === 'secret_dragon'
                          ? '🐉 ATIVANDO: ESCUDO DE PLASMA + VOO RELÂMPAGO!'
                          : (bType === 'secret_void'
                            ? '👁️ ATIVANDO: BARREIRA DO INFINITO + TELEPORTE!'
                            : (bType === 'volcano'
                              ? '🔥 ATIVANDO: MURALHA DE FOGO + INVESTIDA!'
                              : (bType === 'glacial' ? '💎 ATIVANDO: ARMADURA DE DIAMANTE GÉLIDO!' : '🛡️ ATIVANDO: ESCUDO DAS SOMBRAS + INVESTIDA!')))))))));
          } else {
            boss.castStatusText = bType === 'secret_cr7'
              ? '⚽ CONVOCANDO: 6 ARTILHEIROS DO TIME CR7!'
              : (bType === 'secret_adm'
                ? '🛡️ COMANDO :clone 6 — INVOCANDO 6 MODERADORES ADM!'
                : (bType === 'secret_hyper'
                  ? '⚡ INVOCANDO: 6 CYBER-GUARDAS HIPER OVERDRIVE!'
                  : (bType === 'secret_goat'
                    ? '🐐 INVOCANDO: 6 MINI-CABRAS FURIOSAS!'
                    : (bType === 'secret_icon'
                      ? '💠 INVOCANDO: 6 GUARDIÕES DIAMANTE ICON!'
                      : (bType === 'secret_eclipse'
                        ? '✨ INVOCANDO: 6 CAVALEIROS DO ECLIPSE!'
                        : (bType === 'secret_dragon'
                          ? '🐲 INVOCANDO: 5 MINI-DRAGÕES ELÉTRICOS!'
                          : (bType === 'secret_void'
                            ? '🌀 INVOCANDO: 5 GUARDAS DO VAZIO!'
                            : (bType === 'volcano'
                              ? '👹 INVOCANDO: 3 GOLENS DE MAGMA!'
                              : (bType === 'glacial' ? '⛄ INVOCANDO: 4 CAVALEIROS DE GELO!' : '👻 CONJURANDO: GUARDAS ESPECTRAIS!')))))))));
          }
          this._spawnBurst(boss.x, 4.8, boss.z, cfg.themeCol, 14);
          this._updateBossHUD(boss);
        } else if (boss.shieldTimer <= 0 && boss.castStatusText.includes('BARREIRA')) {
          boss.castStatusText = `⚡ ${cfg.desc}`;
          this._updateBossHUD(boss);
        }
      }
    }

    _executeBossAbility(boss, type) {
      const cfg = boss.bossCfg || window.BOSS_TYPES[0];
      const bType = boss.bossType || 'shadow';

      const isSecret = !!cfg.isSecretBoss;
      const legendFx = {
        boss_beckham:    { slamName: '⚽ FALTA CURVADA DE BECKHAM!', mCount: 22, mCols: ['#90caf9', '#ffd740', '#ffffff', '#cfd8dc'], mTxt: '✨ 22 BOLAS COM EFEITO DE BECKHAM!', dash: 38, sTxt: '⚽ 6 GALÁCTICOS DE BECKHAM!' },
        boss_messi:      { slamName: '🐐 DRIBLE RELÂMPAGO DE MESSI!', mCount: 26, mCols: ['#4fc3f7', '#ffffff', '#ffd740', '#00e5ff'], mTxt: '🏆 26 BOLAS DA COPA DE MESSI!', dash: 41, sTxt: '🇦🇷 6 CRAQUES ALBICELESTES!' },
        boss_neymar:     { slamName: '🇧🇷 CARRETILHA DE NEYMAR JR!', mCount: 24, mCols: ['#ffea00', '#00e676', '#2979ff', '#ffffff'], mTxt: '⚡ 24 CHUTES CANARINHOS DE NEYMAR!', dash: 42, sTxt: '🇧🇷 6 DRIBLADORES CANARINHOS!' },
        boss_pele:       { slamName: '👑 GOL DE PLACA DO REI PELÉ!', mCount: 28, mCols: ['#ffd740', '#00e676', '#ffffff', '#ffea00'], mTxt: '👑 28 BOLAS TRICAMPEÃS DO REI PELÉ!', dash: 42, sTxt: '👑 6 LENDAS ETERNAS DO REI!' },
        boss_ronaldinho: { slamName: '🧙‍♂️ ELÁSTICO MÁGICO DO BRUXO!', mCount: 25, mCols: ['#b388ff', '#ff4df0', '#ffd740', '#00f5ff'], mTxt: '✨ 25 BOLAS ENCANTADAS DE RONALDINHO!', dash: 40, sTxt: '🧙‍♂️ 6 MAGOS DO DRIBLE!' },
        boss_mbappe:     { slamName: '⚡ ARRANCADA TURBO DE MBAPPÉ!', mCount: 26, mCols: ['#00e5ff', '#1565c0', '#ff1744', '#ffffff'], mTxt: '🚀 26 MÍSSEIS TURBO DE MBAPPÉ!', dash: 44, sTxt: '🐢 6 VELOCISTAS TURBO!' }
      }[bType];
      if (legendFx) {
        SFX.playSiuuu();
        if (type === 'slam') {
          SFX.playBossSlam();
          this.screenShake = 0.68;
          this.turretStun = 3.2;
          const ringSpds = [19.5, 14.5, 11.0, 8.2, 6.0, 4.4];
          ringSpds.forEach((spd, idx) => {
            this.shockwaves.push({
              x: boss.x, y: 0.4 + idx * 0.2, z: boss.z,
              radius: 0.2, maxRadius: 34 - idx * 2.5, speed: spd,
              color: legendFx.mCols[idx % legendFx.mCols.length], hitPlayer: false
            });
          });
          this._spawnBurst(boss.x, 1.2, boss.z, cfg.themeCol, 38);
          this.showToast(`${legendFx.slamName} Pule para desviar!`, 'warn');
        } else if (type === 'meteors') {
          SFX.playBossMeteor();
          const targets = [{ x: clamp(this.player.x, -20, 20), z: clamp(this.player.z, -8, 28) }];
          for (let i = 1; i < legendFx.mCount; i++) {
            targets.push({ x: boss.x + (Math.random() - 0.5) * 36, z: 12 + Math.random() * 16 });
          }
          targets.forEach((t, idx) => {
            this.meteors.push({
              x: t.x, z: t.z, y: 34 + idx * 2.4, vy: 58, delay: 0.40 + idx * 0.075,
              color: legendFx.mCols[idx % legendFx.mCols.length], isIce: false, impacted: false
            });
          });
          this.showToast(legendFx.mTxt, 'warn');
        } else if (type === 'shield') {
          SFX.playBossShield();
          boss.shieldTimer = 6.2;
          const dx = this.player.x - boss.x;
          const dz = 19.5 - boss.z;
          const d = Math.hypot(dx, dz) || 1;
          boss.dashTimer = 0.68;
          boss.dashVx = (dx / d) * legendFx.dash;
          boss.dashVz = (dz / d) * 8.5;
          this._spawnBurst(boss.x, 3.2, boss.z, cfg.themeCol, 34);
          this.showToast(`🛡️ ${cfg.name} ativou BARREIRA e Investida!`, 'warn');
        } else if (type === 'summon') {
          SFX.playBossSummon();
          for (let i = 0; i < 6; i++) this._spawnBossMinion(boss.x, boss.z, 'cr7');
          this.showToast(legendFx.sTxt, 'warn');
        }
        return;
      }
      if (type === 'slam') {
        if (bType === 'secret_cr7') SFX.playSiuuu();
        if (bType === 'secret_goat') SFX.playGoat();
        SFX.playBossSlam();
        this.screenShake = isSecret ? 0.62 : 0.46;
        this.turretStun = isSecret ? 3.0 : (bType === 'glacial' ? 2.6 : 1.8);
        this.shockwaves.push({
          x: boss.x, y: 0.4, z: boss.z,
          radius: 1.5, maxRadius: isSecret ? 34 : (bType === 'volcano' ? 28 : 25),
          speed: isSecret ? 19.5 : (bType === 'volcano' ? 17.5 : 15.5),
          color: cfg.hazardCol,
          hitPlayer: false
        });
        if (isSecret) {
          this.shockwaves.push({
            x: boss.x, y: 0.65, z: boss.z,
            radius: 0.5, maxRadius: 30, speed: 13.5,
            color: bType === 'secret_cr7' ? '#ffd740' : (bType === 'secret_adm' ? '#ffd740' : (bType === 'secret_hyper' ? '#00f5ff' : (bType === 'secret_goat' ? '#ffffff' : (bType === 'secret_dragon' ? '#00f5ff' : (bType === 'secret_eclipse' ? '#9d4edd' : '#ff4df0'))))),
            hitPlayer: false
          });
        }
        if (bType === 'secret_eclipse' || bType === 'secret_icon' || bType === 'secret_goat' || bType === 'secret_hyper' || bType === 'secret_adm' || bType === 'secret_cr7') {
          this.shockwaves.push({
            x: boss.x, y: 0.85, z: boss.z,
            radius: 0.2, maxRadius: 28, speed: 10.5,
            color: bType === 'secret_cr7' ? '#00c853' : (bType === 'secret_adm' ? '#ff1744' : (bType === 'secret_hyper' ? '#ffd740' : (bType === 'secret_goat' ? '#ffab00' : (bType === 'secret_icon' ? '#ffd740' : '#00f5ff')))), hitPlayer: false
          });
        }
        if (bType === 'secret_icon' || bType === 'secret_hyper' || bType === 'secret_adm' || bType === 'secret_cr7') {
          this.shockwaves.push({
            x: boss.x, y: 1.05, z: boss.z,
            radius: 0.1, maxRadius: 24, speed: 7.5,
            color: '#ffffff', hitPlayer: false
          });
        }
        if (bType === 'secret_hyper' || bType === 'secret_adm' || bType === 'secret_cr7') {
          this.shockwaves.push({
            x: boss.x, y: 1.25, z: boss.z,
            radius: 0.1, maxRadius: 20, speed: 5.5,
            color: bType === 'secret_cr7' ? '#d50000' : (bType === 'secret_adm' ? '#00ff66' : '#ff00ff'), hitPlayer: false
          });
        }
        if (bType === 'secret_adm' || bType === 'secret_cr7') {
          this.shockwaves.push({
            x: boss.x, y: 1.45, z: boss.z,
            radius: 0.1, maxRadius: 18, speed: 4.2,
            color: bType === 'secret_cr7' ? '#ffd740' : '#00f5ff', hitPlayer: false
          });
        }
        this._spawnBurst(boss.x, 1.0, boss.z, cfg.hazardCol, 34);
        const nm = bType === 'secret_cr7' ? '⚽ GRITO SIIIUUU!! ONDA SÊXTUPLA!'
          : (bType === 'secret_adm' ? '🛡️ COMANDO :explode SÊXTUPLO!'
          : (bType === 'secret_hyper' ? '⚡ ONDA HIPER QUÍNTUPLA OVERDRIVE!'
          : (bType === 'secret_goat' ? '🐐 BÉÉÉ SÔNICO TRIPLO!'
          : (bType === 'secret_icon' ? '💠 EXPLOSÃO ICON QUÁDRUPLA!'
          : (bType === 'secret_eclipse' ? '☀️ EXPLOSÃO ECLIPSE TRIPLA!'
          : (bType === 'secret_dragon' ? '⚡ TEMPESTADE DE RAIOS DUPLA!'
          : (bType === 'secret_void' ? '🌌 SUPERNOVA DUPLA DO CAOS!'
          : (bType === 'volcano' ? '🌋 ERUPÇÃO VULCÂNICA!'
          : (bType === 'glacial' ? '❄️ EXPLOSÃO GLACIAL!' : '💥 ONDA DE CHOQUE SOMBRIA!')))))))));
        this.showToast(`${nm} Pule para desviar!`, 'warn');
      } else if (type === 'meteors') {
        if (bType === 'secret_cr7') SFX.playSiuuu();
        if (bType === 'secret_goat') SFX.playGoat();
        SFX.playBossMeteor();
        const count = bType === 'secret_cr7' ? 25 : (bType === 'secret_adm' ? 24 : (bType === 'secret_hyper' ? 20 : (bType === 'secret_icon' ? 18 : (bType === 'secret_goat' ? 15 : (bType === 'secret_eclipse' ? 14 : (bType === 'secret_dragon' ? 12 : (bType === 'secret_void' ? 10 : (bType === 'glacial' ? 8 : (bType === 'volcano' ? 7 : 5)))))))));
        const targets = [{ x: clamp(this.player.x, -20, 20), z: clamp(this.player.z, -8, 28) }];
        for (let i = 1; i < count; i++) {
          targets.push({
            x: boss.x + (Math.random() - 0.5) * 36,
            z: 12 + Math.random() * 16
          });
        }
        const chaosCols = bType === 'secret_cr7'
          ? ['#ffd740', '#d50000', '#00c853', '#ffffff']
          : (bType === 'secret_adm'
            ? ['#00ff66', '#ffd740', '#ff1744', '#ffffff']
            : (bType === 'secret_hyper'
              ? ['#ff00ff', '#00f5ff', '#ffd740', '#ffffff']
              : (bType === 'secret_goat'
                ? ['#ffd740', '#ffffff', '#ffab00']
                : (bType === 'secret_icon'
                  ? ['#00f5ff', '#ffd740', '#ffffff', '#ff4df0']
                  : (bType === 'secret_dragon'
                    ? ['#00f5ff', '#ffe44d', '#ffffff']
                    : (bType === 'secret_eclipse' ? ['#ff9100', '#ffd740', '#9d4edd', '#00f5ff'] : ['#ff4df0', '#ffd740', '#00f5ff', '#ff1744']))))));
        targets.forEach((t, idx) => {
          this.meteors.push({
            x: t.x, z: t.z,
            y: 34 + idx * 2.5,
            vy: bType === 'secret_cr7' ? 58 : (bType === 'secret_adm' ? 56 : (bType === 'secret_hyper' ? 52 : (isSecret ? 46 : (bType === 'glacial' ? 40 : 34)))),
            delay: 0.42 + idx * 0.08,
            color: isSecret ? chaosCols[idx % chaosCols.length] : cfg.hazardCol,
            isIce: bType === 'glacial' || bType === 'secret_dragon' || bType === 'secret_icon' || bType === 'secret_hyper' || bType === 'secret_adm',
            impacted: false
          });
        });
        const mTxt = bType === 'secret_cr7' ? '⚽ 25 BOLAS DE OURO DE BICICLETA CR7!'
          : (bType === 'secret_adm' ? '🔨 COMANDO :meteor 24 MARTELOS BAN!'
          : (bType === 'secret_hyper' ? '⚡ 20 METEOROS PLASMA HIPER OVERDRIVE!'
          : (bType === 'secret_goat' ? '🔔 15 METEOROS DOURADOS DA CABRA!'
          : (bType === 'secret_icon' ? '💎 18 METEOROS DIAMANTE ICON!'
          : (bType === 'secret_eclipse' ? '🌑 14 COMETAS SOLARES & LUNARES!'
          : (bType === 'secret_dragon' ? '🌩️ CHUVA DE 12 RAIOS CELESTIAIS!'
          : (bType === 'secret_void' ? '☄️ APOCALIPSE DE 10 METEOROS CÓSMICOS!'
          : (bType === 'volcano' ? '🔥 7 BOLAS DE FOGO DO VULCÃO!'
          : (bType === 'glacial' ? '🧊 8 ESTALACTITES DE GELO!' : '☄️ CHUVA DE METEOROS ESPECTRAIS!')))))))));
        this.showToast(mTxt, 'warn');
      } else if (type === 'shield') {
        if (bType === 'secret_cr7') SFX.playSiuuu();
        if (bType === 'secret_goat') SFX.playGoat();
        SFX.playBossShield();
        boss.shieldTimer = bType === 'secret_cr7' ? 6.2 : (bType === 'secret_adm' ? 6.0 : (bType === 'secret_hyper' ? 5.6 : (bType === 'secret_icon' ? 5.2 : (isSecret ? 4.8 : (bType === 'glacial' ? 4.4 : 3.8)))));
        const dx = this.player.x - boss.x;
        const dz = 19.5 - boss.z;
        const d = Math.hypot(dx, dz) || 1;
        boss.dashTimer = 0.65;
        boss.dashVx = (dx / d) * (bType === 'secret_cr7' ? 40 : (bType === 'secret_adm' ? 38 : (bType === 'secret_hyper' ? 34 : (bType === 'secret_goat' ? 30 : (bType === 'secret_icon' ? 28 : (isSecret ? 26 : 19))))));
        boss.dashVz = (dz / d) * 8;
        this._spawnBurst(boss.x, 3.2, boss.z, cfg.themeCol, 32);
        this.showToast(`🛡️ ${cfg.name} ativou BARREIRA e Investida!`, 'warn');
      } else if (type === 'summon') {
        if (bType === 'secret_cr7') SFX.playSiuuu();
        if (bType === 'secret_goat') SFX.playGoat();
        SFX.playBossSummon();
        const mKind = bType === 'secret_cr7' ? 'cr7' : (bType === 'secret_adm' ? 'adm' : (bType === 'secret_hyper' ? 'hyper' : (bType === 'secret_goat' ? 'goat' : (bType === 'secret_icon' ? 'icon' : (isSecret ? 'void' : (bType === 'volcano' ? 'magma' : (bType === 'glacial' ? 'frost' : 'specter')))))));
        const mCount = (bType === 'secret_eclipse' || bType === 'secret_icon' || bType === 'secret_goat' || bType === 'secret_hyper' || bType === 'secret_adm' || bType === 'secret_cr7') ? 6 : (isSecret ? 5 : (bType === 'glacial' ? 4 : 3));
        for (let i = 0; i < mCount; i++) {
          this._spawnBossMinion(boss.x, boss.z, mKind);
        }
        const sTxt = bType === 'secret_cr7' ? '⚽ 6 ARTILHEIROS DO TIME CR7 CONVOCADOS!'
          : (bType === 'secret_adm' ? '🛡️ COMANDO :clone 6 MODERADORES ADM!'
          : (bType === 'secret_hyper' ? '⚡ 6 CYBER-GUARDAS HIPER INVOCADOS!'
          : (bType === 'secret_goat' ? '🐐 6 MINI-CABRAS FURIOSAS INVOCADAS!'
          : (bType === 'secret_icon' ? '💠 6 GUARDIÕES DIAMANTE ICON INVOCADOS!'
          : (bType === 'secret_eclipse' ? '✨ 6 CAVALEIROS DO ECLIPSE INVOCADOS!'
          : (bType === 'secret_dragon' ? '🐲 5 MINI-DRAGÕES ELÉTRICOS INVOCADOS!'
          : (bType === 'secret_void' ? '🌀 5 GUARDAS DO VAZIO INVOCADOS!'
          : (bType === 'volcano' ? '👹 3 GOLENS DE MAGMA INVOCADOS!'
          : (bType === 'glacial' ? '⛄ 4 CAVALEIROS DE GELO INVOCADOS!' : '👻 3 ESPECTROS DAS SOMBRAS INVOCADOS!')))))))));
        this.showToast(sTxt, 'warn');
      }
    }

    _updateBossHazards(dt) {
      const p = this.player;

      // Update Shockwave Rings
      for (let i = this.shockwaves.length - 1; i >= 0; i--) {
        const sw = this.shockwaves[i];
        sw.radius += sw.speed * dt;
        if (!sw.hitPlayer && p.y < 1.9) {
          const dist = Math.hypot(p.x - sw.x, p.z - sw.z);
          if (Math.abs(dist - sw.radius) < 1.35) {
            sw.hitPlayer = true;
            p.vy = 17.5;
            p.onGround = false;
            SFX.playBounce();
            this._spawnBurst(p.x, p.y + 1.0, p.z, '#c77dff', 14);
            this._spawnFloatingPop(p.x, p.y + 3.2, p.z, '💥 ONDA DE CHOQUE!', 'error');
          }
        }
        if (sw.radius >= sw.maxRadius) {
          this.shockwaves.splice(i, 1);
        }
      }

      // Update Spectral Meteors
      for (let i = this.meteors.length - 1; i >= 0; i--) {
        const m = this.meteors[i];
        if (m.delay > 0) {
          m.delay -= dt;
          continue;
        }
        m.y -= m.vy * dt;
        if (m.y <= 0.6) {
          SFX.playBossMeteor();
          this.screenShake = Math.max(this.screenShake, 0.24);
          this._spawnBurst(m.x, 0.8, m.z, '#c77dff', 20);
          this._spawnBurst(m.x, 1.4, m.z, '#ffffff', 8);
          if (Math.hypot(p.x - m.x, p.z - m.z) < 2.8 && p.y < 3.0) {
            p.vy = 15.5;
            p.onGround = false;
            this._spawnFloatingPop(p.x, p.y + 3.2, p.z, '☄️ METEORO!', 'error');
          }
          this.meteors.splice(i, 1);
        }
      }
    }

    _updatePet(dt) {
      const p = this.player;
      const k = 1 - Math.exp(-6.0 * dt);
      if (this.state.unlocked.pet_robo) {
        this.pet.bob += dt * 4.5;
        const goalX = p.x - Math.cos(p.yaw) * 2.1;
        const goalY = p.y + 2.8 + Math.sin(this.pet.bob) * 0.35;
        const goalZ = p.z + Math.sin(p.yaw) * 2.1;
        this.pet.x += (goalX - this.pet.x) * k;
        this.pet.y += (goalY - this.pet.y) * k;
        this.pet.z += (goalZ - this.pet.z) * k;
      }

      // Smoothly update up to 12 Equipped Collectible 3D Pets orbiting behind player!
      const eq = this.state.equippedPets || [];
      while (this.petFollowers.length < eq.length) {
        this.petFollowers.push({ x: p.x, y: p.y + 2.5, z: p.z });
      }
      this.petFollowers.length = eq.length;
      const fx = Math.sin(p.yaw), fz = Math.cos(p.yaw);
      const rx = Math.cos(p.yaw), rz = -Math.sin(p.yaw);
      const offsets = [
        { side:  1.9, back: -1.5, h: 2.3 },
        { side: -1.9, back: -1.5, h: 2.5 },
        { side:  0.0, back: -2.6, h: 3.1 },
        { side:  3.5, back: -2.7, h: 2.8 },
        { side: -3.5, back: -2.7, h: 3.0 },
        { side:  0.0, back: -4.2, h: 3.8 },
        { side:  2.4, back: -4.4, h: 3.6 },
        { side: -2.4, back: -4.4, h: 3.6 },
        { side:  4.9, back: -4.1, h: 3.3 },
        { side: -4.9, back: -4.1, h: 3.3 },
        { side:  1.6, back: -5.8, h: 4.4 },
        { side: -1.6, back: -5.8, h: 4.4 }
      ];
      for (let i = 0; i < eq.length; i++) {
        const off = offsets[i % offsets.length];
        const gx = p.x + rx * off.side + fx * off.back;
        const gy = p.y + off.h + Math.sin(this.time * 4.2 + i * 2.1) * 0.32;
        const gz = p.z + rz * off.side + fz * off.back;
        this.petFollowers[i].x += (gx - this.petFollowers[i].x) * k;
        this.petFollowers[i].y += (gy - this.petFollowers[i].y) * k;
        this.petFollowers[i].z += (gz - this.petFollowers[i].z) * k;
      }
    }

    _updateParticlesAndLasers(dt) {
      for (let i = this.particles.length - 1; i >= 0; i--) {
        const pt = this.particles[i];
        pt.life -= dt;
        if (pt.life <= 0) {
          this.particles.splice(i, 1);
          continue;
        }
        pt.vy -= 18 * dt;
        pt.x += pt.vx * dt;
        pt.y += pt.vy * dt;
        pt.z += pt.vz * dt;
        if (pt.y < 0.1) {
          pt.y = 0.1;
          pt.vy *= -0.4;
        }
      }

      for (let i = this.lasers.length - 1; i >= 0; i--) {
        this.lasers[i].life -= dt;
        if (this.lasers[i].life <= 0) this.lasers.splice(i, 1);
      }
    }

    // =========================================================================
    // 3D WORLD RENDERING
    // =========================================================================
    _render() {
      const e = this.engine;
      const c = this.cam;

      // Compute camera eye position from spherical orbit (+ subtle Boss screen shake!)
      const horiz = c.dist * Math.cos(c.pitch);
      const shakeAmt = this.screenShake > 0 ? this.screenShake * 0.65 : 0;
      const sx = shakeAmt ? (Math.random() - 0.5) * shakeAmt : 0;
      const sy = shakeAmt ? (Math.random() - 0.5) * shakeAmt : 0;
      const eyeX = c.targetX + Math.sin(c.yaw) * horiz + sx;
      const eyeY = c.targetY + c.dist * Math.sin(c.pitch) + sy;
      const eyeZ = c.targetZ + Math.cos(c.yaw) * horiz;
      e.setCamera([eyeX, Math.max(1.2, eyeY), eyeZ], [c.targetX + sx, c.targetY + sy, c.targetZ], c.pitch);

      e.beginFrame();

      this._drawEnvironment(e);
      this._drawNeighborhoodHouses(e);
      this._drawPurpleKnightCastle(e);
      this._drawSecretCave(e);
      this._drawEggStation(e);
      this._drawBaseplateAndStructures(e);
      this._drawSkyTower(e);
      this._drawPadsAndBeacon(e);
      this._drawCubes(e);
      this._drawEnemies(e);
      this._drawBossHazards(e);
      this._drawPlayerAvatar(e);
      this._drawRemotePlayers(e);
      this._drawPet(e);
      this._drawParticlesAndLasers(e);

      e.render(this.time);
    }

    _animScale(itemId) {
      const t = this.buildAnim[itemId];
      if (t === undefined || t >= 1) return 1;
      return easeOutBack(t);
    }

    _drawEnvironment(e) {
      // Main lush green studded Roblox grass terrain (clean open horizon without background hill blocks)
      e.box(0, -0.5, 0, 150, 1.0, 150, '#44bd32', MAT.GRASS, 1, 0, 0, 0, false);

      // Asphalt Main Road & Entrance Walkway (widened across the full town!)
      e.box(0, 0.04, 20.0, 128, 0.08, 6.2, '#353b48', MAT.SMOOTH, 1, 0, 0, 0, false);
      // Yellow dashed road stripes
      for (let rx = -56; rx <= 56; rx += 7) {
        e.box(rx, 0.09, 20.0, 3.2, 0.04, 0.4, '#ffd32a', MAT.SMOOTH, 1, 0, 0, 0, false);
      }
      // Entrance walkway connecting road to Tycoon door
      e.box(0, 0.06, 16.0, 6.4, 0.12, 4.4, '#7f8fa6', MAT.STUD, 1, 0, 0, 0, false);

      // Decorative Street Lamps along both sides of the road
      for (const lx of [-48, -36, -15, 15, 32, 50]) {
        e.cyl(lx, 2.8, 16.6, 0.18, 5.6, '#2f3640', MAT.METAL);
        e.box(lx, 5.6, 17.2, 0.3, 0.25, 1.4, '#2f3640', MAT.METAL);
        e.box(lx, 5.4, 17.8, 0.75, 0.3, 0.75, '#fff59d', MAT.NEON);
      }

      // Fluffy Blocky Clouds
      for (const cl of this.clouds) {
        const s = cl.s;
        e.box(cl.x, cl.y, cl.z, 8 * s, 2.1 * s, 5 * s, '#ffffff', MAT.SMOOTH, 0.94, 0, 0, 0, false);
        e.box(cl.x + 2.5 * s, cl.y + 1.1 * s, cl.z, 4.5 * s, 1.8 * s, 3.6 * s, '#f1f8ff', MAT.SMOOTH, 0.94, 0, 0, 0, false);
      }

      // Colorful Rainbow Mini-Obby (Right side outside base)
      for (const ob of this.obbies) {
        e.box(ob.x, ob.y - ob.sy / 2, ob.z, ob.sx, ob.sy, ob.sz, ob.color, MAT.STUD);
        // Glowing neon underside accent
        e.box(ob.x, ob.y - ob.sy - 0.08, ob.z, ob.sx * 0.85, 0.14, ob.sz * 0.85, ob.color, MAT.NEON);

        if (!ob.collected) {
          if (ob.coin) {
            const cy = ob.y + 1.2 + Math.sin(this.time * 3.8 + ob.idx) * 0.25;
            e.cyl(ob.x, cy, ob.z, 0.55, 0.18, '#ffd43b', MAT.METAL, 1, Math.PI / 2, this.time * 2.6 + ob.idx, 0);
          } else if (ob.chest) {
            const cy = ob.y + 0.65;
            e.box(ob.x, cy, ob.z, 2.1, 1.3, 1.4, '#b86b1b', MAT.STUD);
            e.box(ob.x, cy + 0.5, ob.z, 2.2, 0.25, 1.5, '#ffd43b', MAT.METAL);
            e.box(ob.x, cy + 0.1, ob.z + 0.72, 0.42, 0.45, 0.15, '#fff59d', MAT.NEON);
          }
        }
      }
    }

    // --- Neighborhood Houses (6 Enterable Colorful Roblox Houses + Swimming Pool!) ---
    _drawNeighborhoodHouses(e) {
      for (const h of window.NEIGHBORHOOD_HOUSES) {
        const hw = h.w / 2, hd = h.d / 2;
        const doorZ = h.z + h.doorDir * hd;
        const backZ = h.z - h.doorDir * hd;
        const doorHalf = 1.65;
        const sideFrontW = Math.max(0.5, hw - doorHalf);
        const owned = h.ownerItem && !!this.state.unlocked[h.ownerItem];

        // Foundation floor & front walkway to road
        e.box(h.x, 0.12, h.z, h.w + 0.6, 0.24, h.d + 0.6, '#cbd5e1', MAT.STUD);
        const walkLen = Math.abs((h.doorDir < 0 ? 23.1 : 16.9) - doorZ);
        const walkMidZ = (doorZ + (h.doorDir < 0 ? 23.1 : 16.9)) * 0.5;
        e.box(h.x, 0.06, walkMidZ, 3.2, 0.12, Math.max(1.5, walkLen), '#94a3b8', MAT.STUD, 1, 0, 0, 0, false);

        // Walls (Back, Left, Right, Split Front)
        const wallY = h.h * 0.5 + 0.15;
        e.box(h.x, wallY, backZ, h.w, h.h, 0.65, h.wallCol, MAT.STUD);
        e.box(h.x - hw, wallY, h.z, 0.65, h.h, h.d, h.wallCol, MAT.STUD);
        e.box(h.x + hw, wallY, h.z, 0.65, h.h, h.d, h.wallCol, MAT.STUD);
        e.box(h.x - doorHalf - sideFrontW / 2, wallY, doorZ, sideFrontW, h.h, 0.65, h.wallCol, MAT.STUD);
        e.box(h.x + doorHalf + sideFrontW / 2, wallY, doorZ, sideFrontW, h.h, 0.65, h.wallCol, MAT.STUD);
        // Header above doorway
        e.box(h.x, h.h - 0.5, doorZ, doorHalf * 2 + 0.4, 1.3, 0.72, h.trimCol, MAT.STUD);

        // Corner trim pillars
        for (const [cx, cz] of [[h.x - hw, h.z - hd], [h.x + hw, h.z - hd], [h.x - hw, h.z + hd], [h.x + hw, h.z + hd]]) {
          e.box(cx, wallY, cz, 0.9, h.h + 0.1, 0.9, h.trimCol, MAT.STUD);
        }

        // Front & Side glowing windows
        const winOffX = doorHalf + sideFrontW * 0.5;
        e.box(h.x - winOffX, 2.9, doorZ + h.doorDir * 0.08, Math.min(2.2, sideFrontW * 0.62), 1.9, 0.78, '#7dd3fc', MAT.GLASS, 0.55);
        e.box(h.x + winOffX, 2.9, doorZ + h.doorDir * 0.08, Math.min(2.2, sideFrontW * 0.62), 1.9, 0.78, '#7dd3fc', MAT.GLASS, 0.55);
        e.box(h.x - hw, 2.9, h.z, 0.78, 1.9, 3.6, '#7dd3fc', MAT.GLASS, 0.55);
        e.box(h.x + hw, 2.9, h.z, 0.78, 1.9, 3.6, '#7dd3fc', MAT.GLASS, 0.55);

        // Porch canopy + cute flower boxes in front
        const porchZ = doorZ + h.doorDir * 1.1;
        e.box(h.x, 4.2, porchZ, 4.6, 0.3, 2.1, h.trimCol, MAT.STUD);
        e.cyl(h.x - 2.0, 2.1, porchZ + h.doorDir * 0.7, 0.18, 4.1, '#ffffff', MAT.SMOOTH);
        e.cyl(h.x + 2.0, 2.1, porchZ + h.doorDir * 0.7, 0.18, 4.1, '#ffffff', MAT.SMOOTH);
        e.box(h.x - winOffX, 0.7, doorZ + h.doorDir * 0.75, 2.1, 0.55, 0.65, '#8d5524', MAT.STUD);
        e.box(h.x - winOffX, 1.1, doorZ + h.doorDir * 0.75, 1.8, 0.35, 0.45, '#ff6b81', MAT.NEON);
        e.box(h.x + winOffX, 0.7, doorZ + h.doorDir * 0.75, 2.1, 0.55, 0.65, '#8d5524', MAT.STUD);
        e.box(h.x + winOffX, 1.1, doorZ + h.doorDir * 0.75, 1.8, 0.35, 0.45, '#ffd32a', MAT.NEON);

        // Roof styles
        if (h.style === 'pitched') {
          // Layered blocky Roblox stepped gable roof + chimney
          for (let step = 0; step < 5; step++) {
            const rw = h.w + 1.4 - step * 1.9;
            const rd = h.d + 1.2 - step * 1.3;
            if (rw > 1.2 && rd > 1.2) {
              e.box(h.x, h.h + 0.4 + step * 0.65, h.z, rw, 0.68, rd, h.roofCol, MAT.STUD);
            }
          }
          // Cute Chimney
          e.box(h.x + hw * 0.45, h.h + 2.5, h.z - h.doorDir * 1.8, 1.4, 3.2, 1.4, '#7f8c8d', MAT.STUD);
        } else if (h.style === 'mansion') {
          // 2-story Grand Mansion with upper windows, golden balcony & flat VIP terrace roof
          e.box(h.x, h.h + 0.25, h.z, h.w + 1.4, 0.5, h.d + 1.4, h.roofCol, MAT.STUD);
          e.box(h.x, h.h + 0.65, h.z, h.w + 0.8, 0.25, h.d + 0.8, '#ffd43b', MAT.NEON);
          // 2nd-story windows & front balcony
          e.box(h.x - 3.6, 7.1, doorZ + h.doorDir * 0.08, 2.8, 2.2, 0.82, '#7dd3fc', MAT.GLASS, 0.58);
          e.box(h.x + 3.6, 7.1, doorZ + h.doorDir * 0.08, 2.8, 2.2, 0.82, '#7dd3fc', MAT.GLASS, 0.58);
          e.box(h.x, 5.2, doorZ + h.doorDir * 1.5, 6.4, 0.35, 2.8, h.trimCol, MAT.STUD);
          e.box(h.x, 6.0, doorZ + h.doorDir * 2.75, 6.4, 1.2, 0.25, '#ffd43b', MAT.GLASS, 0.55);
        } else {
          // Futuristic Modern Neon Roof
          e.box(h.x, h.h + 0.25, h.z, h.w + 1.0, 0.45, h.d + 1.0, h.roofCol, MAT.STUD);
          e.box(h.x, h.h + 0.6, h.z, h.w + 1.1, 0.22, h.d + 1.1, '#d980fa', MAT.NEON);
          e.box(h.x, h.h + 1.5, h.z - h.doorDir * 1.2, h.w * 0.55, 1.8, h.d * 0.5, '#38bdf8', MAT.GLASS, 0.5);
        }

        // Garage annex for Blue Modern House
        if (h.hasGarage) {
          e.box(h.x - hw - 2.6, 2.1, h.z + 0.6, 4.8, 4.0, 7.4, '#dbeafe', MAT.STUD);
          e.box(h.x - hw - 2.6, 4.3, h.z + 0.6, 5.2, 0.45, 7.8, h.roofCol, MAT.STUD);
          e.box(h.x - hw - 2.6, 1.8, h.z - 3.15, 3.6, 3.1, 0.2, '#94a3b8', MAT.METAL);
        }

        // Swimming Pool beside the Gold Mansion!
        if (h.hasPool) {
          const px = h.x + hw + 5.2, pz = h.z + 0.5;
          e.box(px, 0.14, pz, 8.6, 0.28, 9.8, '#e2e8f0', MAT.STUD);
          const ripple = 0.04 * Math.sin(this.time * 4);
          e.box(px, 0.26 + ripple, pz, 7.0, 0.14, 8.2, '#00d2ff', MAT.NEON, 0.85);
          // Diving board & 2 beach lounge chairs
          e.box(px, 0.55, pz - 4.2, 1.1, 0.15, 2.4, '#ffd43b', MAT.SMOOTH);
          e.box(px + 3.2, 0.5, pz + 1.5, 1.2, 0.4, 2.4, '#ff6b81', MAT.STUD);
          e.box(px + 3.2, 0.5, pz - 1.5, 1.2, 0.4, 2.4, '#2ed573', MAT.STUD);
        }

        // Cozy Interior Furniture (Walk inside any house!)
        const inBack = h.z - h.doorDir * (hd - 1.6);
        e.box(h.x, 0.27, h.z, 4.4, 0.08, 3.4, h.furnitureCol, MAT.SMOOTH);       // Rug
        e.box(h.x, 0.72, h.z + h.doorDir * 0.2, 2.6, 0.6, 1.2, '#8d5524', MAT.STUD); // Table
        e.box(h.x - 2.8, 0.85, h.z, 1.4, 0.9, 3.2, h.furnitureCol, MAT.STUD);    // Sofa
        e.box(h.x, 2.3, inBack, 3.4, 1.8, 0.22, '#1e272e', MAT.SMOOTH);          // TV Frame
        e.box(h.x, 2.3, inBack + h.doorDir * 0.14, 2.9, 1.4, 0.08, '#38bdf8', MAT.NEON); // Glowing TV screen

        // Owned VIP Crown Star spinning on roof!
        if (owned) {
          const sy = h.h + (h.style === 'pitched' ? 4.4 : 2.2) + Math.sin(this.time * 3) * 0.25;
          e.box(h.x, sy, h.z, 1.2, 1.2, 1.2, '#ffd43b', MAT.NEON, 1, this.time * 1.5, this.time * 2.2, 0);
        }
      }
    }

    // --- Purple & Gold Medieval Knight Castle (x = -30, z = 0) ---
    _drawPurpleKnightCastle(e) {
      const cx = -30, cz = 0;
      const owned = !!this.state.unlocked.knight_castle;
      const stoneCol = '#6c7280';
      const purpleCol = '#58327a';
      const goldCol = '#e6b837';

      // Stone foundation & road walkway
      e.box(cx, 0.15, cz, 16.8, 0.3, 16.8, '#8d95a5', MAT.STUD);
      e.box(cx, 0.08, 12.6, 5.4, 0.16, 9.2, '#7b8394', MAT.STUD, 1, 0, 0, 0, false);

      // Castle Walls (with wide open arched Gate at +Z)
      e.box(cx, 4.2, cz - 8, 16.0, 8.2, 1.0, stoneCol, MAT.STUD);       // Back
      e.box(cx - 8, 4.2, cz, 1.0, 8.2, 16.0, stoneCol, MAT.STUD);       // Left
      e.box(cx + 8, 4.2, cz, 1.0, 8.2, 16.0, stoneCol, MAT.STUD);       // Right
      e.box(cx - 5.4, 4.2, cz + 8, 5.2, 8.2, 1.0, stoneCol, MAT.STUD);  // Front-left
      e.box(cx + 5.4, 4.2, cz + 8, 5.2, 8.2, 1.0, stoneCol, MAT.STUD);  // Front-right
      // Grand Gate Arch Header
      e.box(cx, 7.2, cz + 8, 6.2, 2.2, 1.25, purpleCol, MAT.STUD);
      e.box(cx, 8.35, cz + 8.35, 5.8, 0.35, 0.4, goldCol, MAT.METAL);
      // Purple & Gold Royal Banners on Front Walls
      for (const bx of [cx - 5.2, cx + 5.2]) {
        e.box(bx, 4.8, cz + 8.6, 1.5, 4.2, 0.18, purpleCol, MAT.SMOOTH);
        e.box(bx, 4.8, cz + 8.7, 0.5, 3.6, 0.1, owned ? '#ffd43b' : goldCol, owned ? MAT.NEON : MAT.METAL);
      }

      // Roof Deck & Crenellations (Battlements)
      e.box(cx, 8.35, cz, 16.2, 0.4, 16.2, '#555b68', MAT.STUD);
      for (let i = -6; i <= 6; i += 3) {
        e.box(cx + i, 9.1, cz + 8.1, 1.5, 1.2, 0.9, purpleCol, MAT.STUD);
        e.box(cx + i, 9.1, cz - 8.1, 1.5, 1.2, 0.9, purpleCol, MAT.STUD);
      }

      // 4 Majestic Castle Corner Towers with Purple Conical Spires & Gold Tips!
      for (const [tx, tz] of [[cx - 8.2, cz + 8.2], [cx + 8.2, cz + 8.2], [cx - 8.2, cz - 8.2], [cx + 8.2, cz - 8.2]]) {
        e.cyl(tx, 6.2, tz, 2.2, 12.2, stoneCol, MAT.STUD);
        e.cyl(tx, 12.4, tz, 2.55, 0.7, goldCol, MAT.METAL);
        e.cone(tx, 15.2, tz, 2.75, 5.2, purpleCol, MAT.SMOOTH);
        e.box(tx, 18.1, tz, 0.45, 0.9, 0.45, '#ffd43b', MAT.NEON);
      }

      // Flickering Castle Gate Torches
      const flk = 0.15 * Math.sin(this.time * 18);
      for (const fx of [cx - 3.2, cx + 3.2]) {
        e.box(fx, 3.6, cz + 8.75, 0.35, 1.4, 0.35, '#4e342e', MAT.METAL);
        e.box(fx, 4.5 + flk * 0.5, cz + 8.75, 0.58 + flk, 0.75 + flk, 0.58 + flk, '#ff9f1a', MAT.NEON);
      }

      // Interior Royal Throne Room (Walk straight inside!)
      e.box(cx, 0.34, cz + 1.0, 3.2, 0.08, 12.0, purpleCol, MAT.SMOOTH);
      e.box(cx, 0.36, cz + 1.0, 2.6, 0.06, 11.4, goldCol, MAT.METAL);
      // Raised Dais & Golden Throne
      e.box(cx, 0.65, cz - 4.8, 5.6, 0.7, 4.0, '#4a3560', MAT.STUD);
      e.box(cx, 1.6, cz - 5.4, 2.2, 1.2, 1.8, goldCol, MAT.METAL);
      e.box(cx, 3.2, cz - 6.1, 2.4, 3.2, 0.45, goldCol, MAT.METAL);
      e.box(cx, 2.9, cz - 5.82, 1.5, 2.0, 0.18, '#8e44ad', MAT.NEON);

      // Glowing Purple Morph Pad (-33.5, 0, 11.0) -> Step to become Purple Knight!
      const mp = 1 + 0.07 * Math.sin(this.time * 5.5);
      e.box(-33.5, 0.08, 11.0, 2.8, 0.16, 2.8, '#2d1642', MAT.METAL);
      e.box(-33.5, 0.2, 11.0, 2.3 * mp, 0.18, 2.3 * mp, '#b84dff', MAT.NEON);
      e.cyl(-33.5, 2.4, 11.0, 0.35, 4.4, '#c56cf0', MAT.NEON, 0.18, 0, 0, 0, false);

      // Heroic NPC Purple & Gold Armored Knight Guardian standing outside gate!
      const kn = this.turrets.knight;
      const knSwordSwing = kn.swing > 0 ? -1.45 : -0.25 + Math.sin(this.time * 2.2) * 0.08;
      this._drawKnightCharacter(
        e,
        -26.2, 0.0, 11.0,
        kn.yaw, 1.18,
        0, 0.1, knSwordSwing,
        false, false, false, owned
      );
    }

    // --- Secret Enterable Rocky Cave (Matches uploaded Cave image! x = -48, z = 4) ---
    _drawSecretCave(e) {
      const cx = -48, cz = 4;
      const rockDark = '#4e545c';
      const rockMid = '#727982';
      const rockLight = '#8f969e';
      const dirtGold = '#c48f2a';

      // Sandy ochre dirt ground matching the uploaded cave picture + trail to road
      e.box(cx, 0.08, cz + 1.5, 16.0, 0.16, 15.0, dirtGold, MAT.SMOOTH, 1, 0, 0, 0, false);
      e.box(cx, 0.07, 13.8, 5.2, 0.14, 6.8, dirtGold, MAT.SMOOTH, 1, 0, 0, 0, false);

      // Dark cavern interior walls & floor
      e.box(cx, 0.12, cz + 0.5, 11.2, 0.12, 11.2, '#181a20', MAT.SMOOTH, 1, 0, 0, 0, false);
      e.box(cx, 3.8, cz - 6.0, 12.6, 7.6, 2.2, rockDark, MAT.SMOOTH);
      e.box(cx - 6.0, 3.8, cz, 2.4, 7.6, 12.6, rockDark, MAT.SMOOTH);
      e.box(cx + 6.0, 3.8, cz, 2.4, 7.6, 12.6, rockDark, MAT.SMOOTH);

      // Sculpted Rocky Boulder Mountain Exterior & Arched Cave Mouth!
      // Left & right front cliff boulders framing dark arched opening
      e.box(cx - 4.8, 2.2, cz + 5.6, 4.2, 4.4, 3.4, rockMid, MAT.SMOOTH, 1, 0.05, 0.18, -0.1);
      e.box(cx + 4.8, 2.2, cz + 5.6, 4.2, 4.4, 3.4, rockMid, MAT.SMOOTH, 1, 0.05, -0.18, 0.1);
      e.box(cx - 5.6, 5.2, cz + 4.2, 4.0, 4.2, 4.6, rockDark, MAT.SMOOTH, 1, 0.1, 0.25, -0.22);
      e.box(cx + 5.6, 5.2, cz + 4.2, 4.0, 4.2, 4.6, rockDark, MAT.SMOOTH, 1, 0.1, -0.25, 0.22);

      // Upper rocky dome layers forming the jagged stone cave mountain peak!
      e.box(cx, 7.4, cz + 4.6, 8.6, 2.8, 3.8, rockLight, MAT.SMOOTH, 1, 0.08, 0, 0.04);
      e.box(cx, 8.2, cz + 0.2, 13.8, 3.6, 11.8, rockMid, MAT.SMOOTH);
      e.box(cx - 2.6, 9.8, cz + 1.4, 7.4, 3.0, 7.8, rockLight, MAT.SMOOTH, 1, 0.06, 0.15, -0.12);
      e.box(cx + 2.8, 9.5, cz - 0.6, 7.0, 3.2, 7.6, rockDark, MAT.SMOOTH, 1, -0.05, -0.15, 0.12);
      e.box(cx, 11.2, cz + 0.4, 6.2, 2.4, 6.4, rockLight, MAT.SMOOTH, 1, 0, 0.2, 0);

      // Decorative rocks by entrance
      e.box(cx - 6.8, 0.9, cz + 6.8, 2.2, 1.8, 2.0, rockDark, MAT.SMOOTH, 1, 0, 0.4, 0.15);
      e.box(cx + 6.6, 0.8, cz + 6.9, 2.0, 1.6, 1.9, rockMid, MAT.SMOOTH, 1, 0, -0.35, -0.12);

      // Glowing Neon Crystals lining the dark cavern interior!
      const crystalSpots = [
        [cx - 4.2, 1.4, cz + 2.2, '#00f5ff', 0.25],
        [cx + 4.2, 1.4, cz + 2.2, '#c77dff', -0.25],
        [cx - 4.0, 1.6, cz - 3.2, '#00ff88', 0.2],
        [cx + 4.0, 1.6, cz - 3.2, '#ffd740', -0.2]
      ];
      for (const [kx, ky, kz, kcol, kr] of crystalSpots) {
        e.box(kx, ky, kz, 0.75, 2.4, 0.75, kcol, MAT.NEON, 0.92, 0.12, 0.4, kr);
      }

      // Secret Cave 9 Rare Weapons Altar Pad (-48, 0, 6.2)
      const pulse = 1 + 0.07 * Math.sin(this.time * 5.2);
      e.box(cx, 0.22, 6.2, 2.4 * pulse, 0.18, 2.4 * pulse, '#38e8ff', MAT.NEON);
      e.box(cx, 1.9 + Math.sin(this.time * 3.5) * 0.25, 6.2, 0.75, 0.75, 0.75, '#ffffff', MAT.RAINBOW, 1, this.time * 2, this.time * 2.4, 0);

      // Secret Cave Treasure Chest (-48, 0, 1.5)
      if (this.caveChestCooldown <= 0) {
        e.box(cx, 0.85, 1.5, 2.4, 1.4, 1.6, '#3c2557', MAT.STUD);
        e.box(cx, 1.45, 1.5, 2.5, 0.28, 1.7, '#ffd43b', MAT.METAL);
        e.box(cx, 1.0, 2.34, 0.48, 0.48, 0.14, '#38e8ff', MAT.NEON);
      }

      // Mysterious Secret Boss Summon Portal deep inside the cave (-48, 0, -0.8)!
      e.cyl(cx, 0.22, -0.8, 1.45, 0.16, '#120624', MAT.METAL);
      e.cyl(cx, 0.34, -0.8, 1.18, 0.14, '#ffffff', MAT.RAINBOW, 0.95, 0, this.time * 2.5, 0);
      e.cyl(cx, 2.6, -0.8, 0.45, 4.6, '#ff4df0', MAT.NEON, 0.22, 0, 0, 0, false);
    }

    // --- 🏙️ 7-FLOOR SKYSCRAPER TOWER behind the base (x = 0, z = -28) ---
    _drawSkyTower(e) {
      const n = this._towerFloorsBuilt();
      if (n === 0) return;
      const themes = ['#ef4444', '#f97316', '#facc15', '#22c55e', '#06b6d4', '#8b5cf6', '#ffd740'];
      for (let k = 1; k <= n; k++) {
        const s = this._animScale('torre_andar_' + k);
        const fy = this._towerFloorY(k);
        const col = themes[k - 1];
        const h = 5.6 * s;
        const cy = fy + h * 0.5;
        // Floor slab + neon trim
        e.box(0, fy - 0.2, -28, 14.4 * s, 0.4, 12.4 * s, k === 7 ? '#fff8e1' : '#e2e8f0', MAT.STUD);
        e.box(0, fy - 0.2, -21.85, 14.6 * s, 0.46, 0.22, col, MAT.NEON);
        // 4 corner pillars
        for (const [px, pz] of [[-6.8, -33.8], [6.8, -33.8], [-6.8, -22.2], [6.8, -22.2]]) {
          e.box(px, cy, pz, 0.7, h, 0.7, '#334155', MAT.METAL);
        }
        // Glass walls (back + sides) tinted by floor color
        e.box(0, cy, -34, 13.6, h, 0.35, '#1e293b', MAT.STUD);
        e.box(0, cy, -33.75, 12.6, 3.4 * s, 0.2, col, MAT.GLASS, 0.42);
        e.box(-7, cy, -28, 0.35, h, 12.0, col, MAT.GLASS, 0.36);
        e.box(7, cy, -28, 0.35, h, 12.0, col, MAT.GLASS, 0.36);
        if (k > 1) e.box(0, fy + 0.6, -22, 13.6, 1.2 * s, 0.25, '#7dd3fc', MAT.GLASS, 0.5);
        // Giant neon floor number on the front face
        e.box(-4.6, fy + 4.6, -21.7, 2.2, 1.1 * s, 0.2, col, MAT.NEON);
        // Elevator shaft (glass tube + glowing pad)
        e.cyl(5.3, fy + 0.08, -23.6, 1.0, 0.16, col, MAT.NEON);
        if (n >= 2) e.cyl(5.3, fy + 2.8, -23.6, 1.15, h, '#bae6fd', MAT.GLASS, 0.22);
        // Decorations per floor
        if (k === 7) {
          // 👑 Cobertura VIP: Golden throne, crown, jacuzzi & red carpet!
          e.box(0, fy + 0.05, -27, 3.0, 0.1, 8.0, '#d50000', MAT.SMOOTH);
          e.box(0, fy + 0.9, -32.4, 2.6, 1.8, 1.8, '#ffd740', MAT.METAL);
          e.box(0, fy + 2.6, -33.1, 2.6, 2.6, 0.5, '#ffd740', MAT.METAL);
          e.box(0, fy + 4.4 + Math.sin(this.time * 3) * 0.2, -32.4, 1.2, 0.6, 1.2, '#ffd740', MAT.NEON, 1, 0, this.time * 1.5, 0);
          e.box(-4.2, fy + 0.4, -30.5, 3.4, 0.8, 3.4, '#ffffff', MAT.SMOOTH);
          e.box(-4.2, fy + 0.72, -30.5, 3.0, 0.2, 3.0, '#22d3ee', MAT.GLASS, 0.75);
        } else {
          // Office floor: money vault cube + sofa + plant
          e.box(-4.5, fy + 0.7, -31.5, 1.4, 1.4, 1.4, col, MAT.METAL, 1, 0, this.time * 0.8, 0);
          e.box(-4.5, fy + 1.7, -31.5, 0.6, 0.6, 0.6, '#38ff8c', MAT.NEON, 1, this.time * 2, this.time * 2, 0);
          e.box(1.5, fy + 0.45, -32.6, 4.0, 0.9, 1.3, '#475569', MAT.SMOOTH);
          e.box(1.5, fy + 1.1, -33.1, 4.0, 0.9, 0.35, col, MAT.SMOOTH);
          e.cyl(-5.8, fy + 0.4, -24.2, 0.4, 0.8, '#92400e', MAT.SMOOTH);
          e.box(-5.8, fy + 1.2, -24.2, 0.9, 0.9, 0.9, '#22c55e', MAT.STUD);
        }
      }
      if (n === 7) {
        // Rooftop + antenna + rotating beacon + giant golden "7"
        const ry = this._towerFloorY(8);
        const s = this._animScale('torre_andar_7');
        e.box(0, ry - 0.2, -28, 14.6 * s, 0.4, 12.6 * s, '#334155', MAT.STUD);
        e.box(0, ry - 0.2, -21.8, 14.8 * s, 0.5, 0.26, '#ffd740', MAT.NEON);
        e.cyl(3.5, ry + 4.0 * s, -30, 0.18, 8.0 * s, '#94a3b8', MAT.METAL);
        e.box(3.5, ry + 8.2 * s, -30, 0.6, 0.6, 0.6, '#ff1744', MAT.NEON, 1, 0, this.time * 4, 0);
        e.box(-2.2, ry + 3.6, -28, 3.6 * s, 0.9, 0.6, '#ffd740', MAT.NEON);
        e.box(-1.4, ry + 1.9, -28, 0.9, 3.2 * s, 0.6, '#ffd740', MAT.NEON, 1, 0, 0, -0.38);
      }
    }

    // --- 3D Roblox Pet Egg Hatcher Station in Central Town Square (x = 0, z = 28.2) ---
    _drawEggStation(e) {
      const sx = 0, sz = 28.2;
      e.box(sx, 0.14, sz, 21.8, 0.28, 4.4, '#1e293b', MAT.STUD);
      e.box(sx, 0.30, sz, 21.4, 0.10, 4.0, '#ffd740', MAT.NEON);

      const eggPos = [
        { x: sx - 9.6, col: '#29b6f6', acc: '#81d4fa', rainbow: false, cosmic: false, iconTier: false, goatTier: false, hyperTier: false, admTier: false, cr7Tier: false },
        { x: sx - 7.2, col: '#ffb300', acc: '#ffe082', rainbow: false, cosmic: false, iconTier: false, goatTier: false, hyperTier: false, admTier: false, cr7Tier: false },
        { x: sx - 4.8, col: '#d500f9', acc: '#00f5ff', rainbow: true,  cosmic: false, iconTier: false, goatTier: false, hyperTier: false, admTier: false, cr7Tier: false },
        { x: sx - 2.4, col: '#120824', acc: '#ffd740', rainbow: true,  cosmic: true,  iconTier: false, goatTier: false, hyperTier: false, admTier: false, cr7Tier: false },
        { x: sx,       col: '#00f5ff', acc: '#ffffff', rainbow: false, cosmic: true,  iconTier: true,  goatTier: false, hyperTier: false, admTier: false, cr7Tier: false },
        { x: sx + 2.4, col: '#ffffff', acc: '#ffd740', rainbow: false, cosmic: true,  iconTier: false, goatTier: true,  hyperTier: false, admTier: false, cr7Tier: false },
        { x: sx + 4.8, col: '#ff00ff', acc: '#00f5ff', rainbow: true,  cosmic: true,  iconTier: true,  goatTier: false, hyperTier: true,  admTier: false, cr7Tier: false },
        { x: sx + 7.2, col: '#00ff66', acc: '#ffd740', rainbow: false, cosmic: true,  iconTier: false, goatTier: false, hyperTier: false, admTier: true,  cr7Tier: false },
        { x: sx + 9.6, col: '#d50000', acc: '#ffd740', rainbow: false, cosmic: true,  iconTier: false, goatTier: false, hyperTier: false, admTier: false, cr7Tier: true  }
      ];
      eggPos.forEach((eg, idx) => {
        const bob = Math.sin(this.time * 3.4 + idx * 1.4) * 0.2;
        const spin = this.time * 1.4 + idx;
        e.cyl(eg.x, 0.55, sz, 0.84, 0.55, '#334155', MAT.METAL);
        e.cyl(eg.x, 0.85, sz, 0.68, 0.12, eg.cr7Tier ? '#ffd740' : (eg.admTier ? '#00ff66' : (eg.hyperTier ? '#ff00ff' : (eg.goatTier ? '#ffd740' : (eg.iconTier ? '#00f5ff' : (eg.cosmic ? '#ffd740' : eg.col))))), MAT.NEON);
        const ey = 1.85 + bob;
        const mType = (eg.admTier || eg.cr7Tier) ? MAT.NEON : (eg.hyperTier ? MAT.RAINBOW : (eg.iconTier ? MAT.NEON : (eg.rainbow ? MAT.RAINBOW : MAT.SMOOTH)));
        e.cyl(eg.x, ey - 0.28, sz, 0.64, 0.62, eg.col, mType, 1, 0, spin, 0);
        e.cyl(eg.x, ey + 0.16, sz, 0.56, 0.52, eg.col, mType, 1, 0, spin, 0);
        e.cone(eg.x, ey + 0.62, sz, 0.52, 0.58, eg.acc, eg.rainbow ? MAT.RAINBOW : MAT.NEON, 1, 0, spin, 0);
        if (eg.cosmic) {
          e.cyl(eg.x, ey + 0.1, sz, 1.02, 0.08, eg.cr7Tier ? '#00c853' : (eg.admTier ? '#00ff66' : (eg.hyperTier ? '#ff00ff' : '#ffd740')), MAT.NEON, 0.9, 0.45, this.time * 2.5, 0);
        }
        if (eg.iconTier) {
          e.cyl(eg.x, ey + 0.1, sz, 1.02, 0.08, '#00f5ff', MAT.NEON, 0.95, -0.45, -this.time * 2.8, 0);
          e.box(eg.x, ey + 1.18, sz, 0.40, 0.40, 0.40, eg.hyperTier ? '#ff00ff' : '#00f5ff', MAT.NEON, 1, this.time * 3, this.time * 4, 0.785);
        }
        if (eg.hyperTier) {
          e.cyl(eg.x, ey + 0.1, sz, 1.16, 0.08, '#ffd740', MAT.NEON, 0.95, 0.05, this.time * 4.0, 0);
        }
        if (eg.admTier) {
          e.cyl(eg.x, ey + 0.1, sz, 1.16, 0.08, '#ffd740', MAT.NEON, 0.95, -0.45, -this.time * 3.8, 0);
          e.cyl(eg.x, ey + 0.1, sz, 1.24, 0.08, '#ff1744', MAT.NEON, 0.9, 0.1, this.time * 4.2, 0);
          // Floating Mini Ban Hammer Emblem above Ovo ADM!
          e.box(eg.x, ey + 1.18, sz, 0.16, 0.72, 0.16, '#ffd740', MAT.METAL, 1, 0, spin, 0.35);
          e.box(eg.x, ey + 1.48, sz, 0.68, 0.32, 0.36, '#ff1744', MAT.NEON, 1, 0, spin, 0.35);
        }
        if (eg.cr7Tier) {
          e.cyl(eg.x, ey + 0.1, sz, 1.16, 0.08, '#ffd740', MAT.NEON, 0.95, -0.45, -this.time * 4.0, 0);
          // Spinning Golden Ballon d'Or Soccer Ball above Ovo CR7!
          e.box(eg.x, ey + 1.38, sz, 0.56, 0.56, 0.56, '#ffd740', MAT.NEON, 1, spin * 2, spin * 2.5, 0);
          e.box(eg.x, ey + 1.38, sz, 0.60, 0.22, 0.22, '#111111', MAT.SMOOTH, 1, spin * 2, spin * 2.5, 0);
        }
        if (eg.goatTier) {
          e.box(eg.x - 0.36, ey + 0.92, sz, 0.16, 0.65, 0.16, '#ffd740', MAT.METAL, 1, -0.35, spin, 0.35);
          e.box(eg.x + 0.36, ey + 0.92, sz, 0.16, 0.65, 0.16, '#ffd740', MAT.METAL, 1, -0.35, spin, -0.35);
          e.box(eg.x, ey + 1.15, sz, 0.52, 0.26, 0.52, '#ffd740', MAT.NEON, 1, 0, spin, 0);
        }
      });
    }

    // --- Detailed 3D Purple & Gold Medieval Knight Character (Matches Uploaded Image!) ---
    _drawKnightCharacter(e, px, py, pz, yaw, scale, legSwing, leftArmPitch, rightArmPitch, hasSpeed, hasGravity, hasBlaster, hasCrown) {
      const fx = Math.sin(yaw), fz = Math.cos(yaw);
      const rx = Math.cos(yaw), rz = -Math.sin(yaw);
      const s = scale;

      const part = (lx, ly, lz, sx, sy, sz, col, mat, pitch = 0, roll = 0) => {
        const wx = px + (rx * lx + fx * lz) * s;
        const wy = py + ly * s;
        const wz = pz + (rz * lx + fz * lz) * s;
        e.box(wx, wy, wz, sx * s, sy * s, sz * s, col, mat, 1, pitch, yaw, roll);
      };

      const purple = '#59337a';
      const darkPurple = '#3c2056';
      const gold = '#e5b83b';
      const silver = '#cfd8dc';
      const leather = '#7c4a26';

      // Armored Purple & Gold Greaves (Legs)
      part(-0.31, 0.58, 0, 0.54, 1.16, 0.58, darkPurple, MAT.METAL, legSwing);
      part( 0.31, 0.58, 0, 0.54, 1.16, 0.58, darkPurple, MAT.METAL, -legSwing);
      part(-0.31, 0.58, 0.31, 0.34, 0.32, 0.08, gold, MAT.METAL, legSwing);   // Left knee plate
      part( 0.31, 0.58, 0.31, 0.34, 0.32, 0.08, gold, MAT.METAL, -legSwing);  // Right knee plate

      // Armored Breastplate Torso + Silver Center Crest + Brown Leather Belt
      part(0, 1.74, 0, 1.24, 1.22, 0.70, purple, MAT.METAL);
      part(0, 1.84, 0.36, 0.68, 0.72, 0.10, silver, MAT.METAL);       // Silver chest medallion
      part(0, 1.84, 0.41, 0.24, 0.56, 0.06, gold, MAT.METAL);         // Gold chest inlay
      part(0, 1.20, 0, 1.30, 0.22, 0.76, leather, MAT.SMOOTH);        // Leather waist belt
      part(0, 1.20, 0.40, 0.30, 0.26, 0.08, gold, MAT.METAL);         // Gold belt buckle

      // Armored Tabard (Front Skirt) & Flowing Royal Purple/Gold Cape (Back)
      part(0, 0.85, 0.34, 0.52, 0.72, 0.09, purple, MAT.SMOOTH);
      part(0, 0.85, 0.37, 0.14, 0.66, 0.06, gold, MAT.METAL);
      part(0, 1.28, -0.42, 1.18, 1.65, 0.12, darkPurple, MAT.SMOOTH, 0.14);
      part(0, 0.50, -0.52, 1.20, 0.16, 0.14, gold, MAT.METAL, 0.14);

      // Massive Ornate Layered Shoulder Pauldrons (Signature Knight Silhouette!)
      part(-0.92, 2.22, 0, 0.74, 0.56, 0.84, purple, MAT.METAL, 0, 0.22);
      part(-0.96, 2.48, 0, 0.76, 0.14, 0.86, gold, MAT.METAL, 0, 0.22);
      part( 0.92, 2.22, 0, 0.74, 0.56, 0.84, purple, MAT.METAL, 0, -0.22);
      part( 0.96, 2.48, 0, 0.76, 0.14, 0.86, gold, MAT.METAL, 0, -0.22);

      // Gauntleted Arms
      part(-0.88, 1.62, 0, 0.46, 1.05, 0.52, purple, MAT.METAL, leftArmPitch);
      part( 0.88, 1.62, 0, 0.46, 1.05, 0.52, purple, MAT.METAL, rightArmPitch);
      part(-0.88, 1.22, 0, 0.50, 0.24, 0.56, gold, MAT.METAL, leftArmPitch);
      part( 0.88, 1.22, 0, 0.50, 0.24, 0.56, gold, MAT.METAL, rightArmPitch);

      // Coils if active
      if (hasSpeed) part(0.88, 1.48, 0, 0.60, 0.16, 0.66, '#ff3b30', MAT.NEON, rightArmPitch);
      if (hasGravity) part(-0.88, 1.48, 0, 0.60, 0.16, 0.66, '#2979ff', MAT.NEON, leftArmPitch);

      // Left Arm: Purple & Gold Medieval Heater Shield!
      part(-1.20, 1.48, 0.22, 0.16, 1.38, 1.02, darkPurple, MAT.METAL, leftArmPitch * 0.4);
      part(-1.26, 1.48, 0.22, 0.10, 1.44, 1.08, gold, MAT.METAL, leftArmPitch * 0.4);
      part(-1.30, 1.48, 0.22, 0.08, 1.18, 0.82, purple, MAT.METAL, leftArmPitch * 0.4);
      part(-1.33, 1.54, 0.22, 0.08, 0.45, 0.26, silver, MAT.METAL, leftArmPitch * 0.4);

      // Right Hand: Great Silver & Gold Broadsword (or Sci-Fi Blaster if toggled on!)
      if (hasBlaster) {
        part(0.90, 1.58, 0.55, 0.24, 0.26, 0.85, '#1e272e', MAT.METAL, 0);
        part(0.90, 1.62, 0.92, 0.18, 0.16, 0.35, '#00f5ff', MAT.NEON, 0);
      } else {
        const swP = -0.28 + rightArmPitch * 0.45;
        // Hilt, Golden Crossguard & Long Gleaming Silver Broadsword!
        part(0.96, 1.18, 0.42, 0.14, 0.14, 0.56, leather, MAT.SMOOTH, swP);
        part(0.96, 1.27, 0.72, 0.62, 0.18, 0.16, gold, MAT.METAL, swP);
        part(0.96, 1.53, 1.62, 0.12, 0.28, 1.85, silver, MAT.METAL, swP);
        part(0.96, 1.55, 1.58, 0.15, 0.08, 1.55, '#ffffff', MAT.NEON, swP);
      }

      // Medieval Purple Steel Helmet + Crest Fin + Gold T-Visor!
      part(0, 2.78, 0, 0.88, 0.90, 0.90, purple, MAT.METAL);
      part(0, 2.40, 0, 0.94, 0.16, 0.94, gold, MAT.METAL);           // Gold neck collar
      part(0, 3.30, -0.04, 0.18, 0.34, 0.86, purple, MAT.METAL);     // Helmet dorsal crest fin
      part(0, 3.44, -0.02, 0.20, 0.12, 0.82, gold, MAT.METAL);       // Gold ridge trim
      // Classic Medieval T-Visor Slit with Gold Frame
      part(0, 2.84, 0.46, 0.68, 0.16, 0.08, '#14101a', MAT.SMOOTH);  // Eye slit
      part(0, 2.66, 0.46, 0.16, 0.42, 0.08, '#14101a', MAT.SMOOTH);  // Nose slit
      part(0, 2.94, 0.45, 0.72, 0.08, 0.08, gold, MAT.METAL);        // Visor brow trim
      part(0, 2.84, 0.47, 0.46, 0.07, 0.05, '#ffd54f', MAT.NEON);    // Subtle heroic golden eye glow

      if (hasCrown) {
        part(0, 3.60, 0, 0.75, 0.26, 0.75, '#ffd43b', MAT.NEON);
      }
    }

    _drawBaseplateAndStructures(e) {
      const U = this.state.unlocked;

      // Tycoon Baseplate Foundation (28x28)
      e.box(0, 0.125, 0, 28.0, 0.25, 28.0, '#dce4ec', MAT.STUD);
      // Glowing Neon Cyan Foundation Border Trim
      e.box(0, 0.14, 14.15, 28.6, 0.28, 0.35, '#00d2ff', MAT.NEON);
      e.box(0, 0.14, -14.15, 28.6, 0.28, 0.35, '#00d2ff', MAT.NEON);
      e.box(-14.15, 0.14, 0, 0.35, 0.28, 28.6, '#00d2ff', MAT.NEON);
      e.box(14.15, 0.14, 0, 0.35, 0.28, 28.6, '#00d2ff', MAT.NEON);

      // --- 1. Starter Dropper + Conveyor 1 + Collector + Cash Vault ---
      if (U.starter_dropper) {
        const s = this._animScale('starter_dropper');
        // Main Conveyor Belt 1 (x = -6.5, z = -11.0 .. 6.2)
        e.box(-6.5, 0.7 * s, -2.4, 3.1, 0.9 * s, 17.2, '#2c3e50', MAT.CONVEYOR);
        // Side rails
        e.box(-8.15, 0.95 * s, -2.4, 0.22, 0.6 * s, 17.2, '#34495e', MAT.METAL);
        e.box(-4.85, 0.95 * s, -2.4, 0.22, 0.6 * s, 17.2, '#34495e', MAT.METAL);

        // Collector Furnace 1 (z = 7.2)
        e.box(-6.5, 1.5 * s, 7.2, 3.8, 2.5 * s, 2.4, '#2c3a47', MAT.STUD);
        e.box(-6.5, 1.45 * s, 5.95, 2.7, 1.3 * s, 0.2, '#00ff88', MAT.NEON);
        e.box(-6.5, 2.9 * s, 7.2, 3.0, 0.4 * s, 1.8, '#00d2ff', MAT.NEON);

        // Cash Collector Vault & Glowing Yellow Pad (-1.8, 0.25, 7.5)
        e.box(-1.8, 1.55 * s, 5.9, 2.8, 2.6 * s, 0.9, '#222f3e', MAT.STUD);
        e.box(-1.8, 1.9 * s, 6.38, 2.2, 1.15 * s, 0.12, '#00ff88', MAT.NEON);
        // Yellow Money Pad
        const cashPulse = this.state.pendingCash >= 1 ? (1 + 0.08 * Math.sin(this.time * 6)) : 1;
        e.box(-1.8, 0.36, 7.5, 2.5 * cashPulse, 0.22, 2.5 * cashPulse, '#ffbe0b', MAT.NEON);
        e.box(-1.8, 0.28, 7.5, 2.9, 0.1, 2.9, '#574b00', MAT.SMOOTH);

        // Dropper 1 (Basic)
        this._drawDropper(e, -10.0, 0.25, -10.0, '#7f8fa6', '#9aa7b8', s);
      }

      if (U.dropper_2) this._drawDropper(e, -10.0, 0.25, -7.9, '#c0392b', '#e67e22', this._animScale('dropper_2'));
      if (U.dropper_3) this._drawDropper(e, -10.0, 0.25, -5.8, '#d4a017', '#ffd43b', this._animScale('dropper_3'));
      if (U.dropper_4) this._drawDropper(e, -10.0, 0.25, -3.7, '#009432', '#00e676', this._animScale('dropper_4'));
      if (U.dropper_5) this._drawDropper(e, -10.0, 0.25, -1.6, '#0984e3', '#40e0ff', this._animScale('dropper_5'));

      // Upgrader 1 (Laser Scanner 2x at z = 0.8)
      if (U.upgrader_1) {
        const s = this._animScale('upgrader_1');
        e.box(-8.5, 2.0 * s, 0.8, 0.7, 3.6 * s, 1.1, '#222f3e', MAT.METAL);
        e.box(-4.5, 2.0 * s, 0.8, 0.7, 3.6 * s, 1.1, '#222f3e', MAT.METAL);
        e.box(-6.5, 3.65 * s, 0.8, 4.8, 0.75 * s, 1.2, '#00a8ff', MAT.STUD);
        e.box(-6.5, 2.1 * s, 0.8, 3.2, 2.3 * s, 0.18, '#00f5ff', MAT.GLASS, 0.48);
      }

      // Upgrader 2 (Plasma Furnace 3x at z = 3.6)
      if (U.upgrader_2) {
        const s = this._animScale('upgrader_2');
        e.box(-8.5, 2.1 * s, 3.6, 0.8, 3.8 * s, 1.4, '#3d2c2e', MAT.METAL);
        e.box(-4.5, 2.1 * s, 3.6, 0.8, 3.8 * s, 1.4, '#3d2c2e', MAT.METAL);
        e.box(-6.5, 3.85 * s, 3.6, 5.0, 0.9 * s, 1.6, '#e67e22', MAT.STUD);
        e.box(-6.5, 2.2 * s, 3.6, 3.2, 2.5 * s, 0.25, '#ff9f1a', MAT.GLASS, 0.55);
      }

      // Auto-Collector Satellite Dish on Cash Vault
      if (U.auto_collect) {
        const s = this._animScale('auto_collect');
        e.cyl(-1.8, 3.4 * s, 5.9, 0.2, 1.3 * s, '#95a5a6', MAT.METAL);
        e.cyl(-1.8, 4.15 * s, 5.9, 0.85 * s, 0.22, '#00f5ff', MAT.NEON, 1, 0.4, this.time * 2.2, 0);
      }

      // --- 2. Ground Floor Walls & Entrance Arch ---
      if (U.floor_walls_1) {
        const s = this._animScale('floor_walls_1');
        const h = 7.0 * s;
        const cy = 0.25 + h * 0.5;
        // Front wall left & right
        e.box(-8.5, cy, 13.5, 10.2, h, 0.75, '#f1f5f9', MAT.STUD);
        e.box(8.5, cy, 13.5, 10.2, h, 0.75, '#f1f5f9', MAT.STUD);
        // Front windows
        e.box(-8.5, cy + 0.3, 13.5, 5.4, 2.8 * s, 0.85, '#38bdf8', MAT.GLASS, 0.52);
        e.box(8.5, cy + 0.3, 13.5, 5.4, 2.8 * s, 0.85, '#38bdf8', MAT.GLASS, 0.52);

        // Side & Back walls
        e.box(-13.5, cy, 0, 0.75, h, 27.4, '#e2e8f0', MAT.STUD);
        e.box(13.5, cy, 0, 0.75, h, 27.4, '#e2e8f0', MAT.STUD);
        e.box(0, cy, -13.5, 27.4, h, 0.75, '#e2e8f0', MAT.STUD);

        // Blue/Cyan Roblox Corner Pillars & Top Trim
        for (const [cx, cz] of [[-13.5, 13.5], [13.5, 13.5], [-13.5, -13.5], [13.5, -13.5]]) {
          e.box(cx, cy, cz, 1.35, h + 0.2, 1.35, '#1e88e5', MAT.STUD);
        }
        // Entrance Archway Header
        e.box(0, 6.75 * s, 13.5, 7.6, 1.1 * s, 1.1, '#1e88e5', MAT.STUD);
        e.box(0, 7.25 * s, 13.9, 6.6, 0.28 * s, 0.25, '#00f5ff', MAT.NEON);
      }

      // --- 3. Laser Door ---
      if (U.laser_door) {
        const s = this._animScale('laser_door');
        // Side frame emitters
        e.box(-3.45, 3.2 * s, 13.5, 0.55, 6.0 * s, 0.95, '#1e272e', MAT.METAL);
        e.box(3.45, 3.2 * s, 13.5, 0.55, 6.0 * s, 0.95, '#1e272e', MAT.METAL);

        // Fade lasers smoothly when owner approaches
        const distPlayer = Math.hypot(this.player.x, this.player.z - 13.5);
        const doorAlpha = distPlayer < 3.6 ? 0.14 : 0.62;
        e.box(0, 3.1 * s, 13.5, 6.3, 5.6 * s, 0.18, '#00f5ff', MAT.GLASS, doorAlpha);
        for (let ly = 1.1; ly <= 5.4; ly += 1.05) {
          e.box(0, ly * s, 13.5, 6.4, 0.12, 0.22, '#7ef9ff', MAT.NEON, Math.min(1, doorAlpha + 0.25));
        }
      }

      // --- 4. Gear Pedestals & Pet Station ---
      if (U.speed_coil) {
        this._drawGearPedestal(e, 11.2, 0.25, 6.2, '#ff3b30', this._animScale('speed_coil'));
      }
      if (U.blaster_gear) {
        this._drawGearPedestal(e, 11.2, 0.25, 2.0, '#00e5ff', this._animScale('blaster_gear'));
      }
      if (U.gravity_coil) {
        this._drawGearPedestal(e, 11.2, 0.25, -2.2, '#2979ff', this._animScale('gravity_coil'));
      }
      if (U.pet_robo) {
        this._drawGearPedestal(e, 11.2, 0.25, -6.4, '#ffd43b', this._animScale('pet_robo'));
      }

      // --- 5. Defense Turrets ---
      if (U.turret_left) {
        this._drawTurret(e, -11.5, 0.25, 14.8, this.turrets.left.yaw, '#00e5ff', this._animScale('turret_left'), false);
      }
      if (U.turret_right) {
        this._drawTurret(e, 11.5, 0.25, 14.8, this.turrets.right.yaw, '#ff4757', this._animScale('turret_right'), false);
      }

      // --- 6. Second Floor + Stairs + Jump Pad ---
      if (U.second_floor) {
        const s = this._animScale('second_floor');
        // Slabs (matching exact colliders)
        e.box(-6.5, 7.05, 0, 14.2 * s, 0.4, 27.6 * s, '#dbe4ee', MAT.STUD);
        e.box(7.1, 7.05, -12.3, 13.0 * s, 0.4, 2.6 * s, '#dbe4ee', MAT.STUD);
        e.box(7.1, 7.05, 5.3, 13.0 * s, 0.4, 16.6 * s, '#dbe4ee', MAT.STUD);
        e.box(10.7, 7.05, -7.0, 5.8 * s, 0.4, 8.0 * s, '#dbe4ee', MAT.STUD);

        // Glowing Neon Stairs
        for (let i = 0; i < 14; i++) {
          const sy = 0.25 + (i + 1) * 0.5;
          const sz = -3.1 - i * 0.58;
          e.box(5.8, sy - 0.25, sz, 3.3, 0.42, 0.65, i % 2 === 0 ? '#1e88e5' : '#29b6f6', MAT.STUD);
        }

        // Jump Pad 1 (Ground -> 2nd Floor)
        e.cyl(2.2, 0.42, -8.5, 1.35, 0.28, '#1e272e', MAT.METAL);
        e.cyl(2.2, 0.56, -8.5, 1.05, 0.14, '#2ed573', MAT.NEON);
      }

      // --- 7. 2nd Floor Conveyor + Droppers + Galactic Portal ---
      if (U.floor2_conveyor) {
        const s = this._animScale('floor2_conveyor');
        e.box(-6.0, 7.25 + 0.45 * s, -2.0, 3.1, 0.9 * s, 16.4, '#2c3e50', MAT.CONVEYOR);
        e.box(-7.65, 7.25 + 0.7 * s, -2.0, 0.22, 0.6 * s, 16.4, '#8e44ad', MAT.NEON);
        e.box(-4.35, 7.25 + 0.7 * s, -2.0, 0.22, 0.6 * s, 16.4, '#8e44ad', MAT.NEON);
        // Collector 2
        e.box(-6.0, 7.25 + 1.45 * s, 7.0, 3.8, 2.5 * s, 2.4, '#2c2246', MAT.STUD);
        e.box(-6.0, 7.25 + 1.45 * s, 5.75, 2.7, 1.3 * s, 0.2, '#d980fa', MAT.NEON);
        // Ruby Dropper
        this._drawDropper(e, -9.5, 7.25, -8.8, '#b71540', '#ff2e63', s);
      }

      if (U.floor2_dropper_2) {
        this._drawDropper(e, -9.5, 7.25, -5.4, '#6c5ce7', '#ffffff', this._animScale('floor2_dropper_2'), true);
      }

      if (U.floor2_dropper_3) {
        const s = this._animScale('floor2_dropper_3');
        this._drawDropper(e, -9.5, 7.25, -2.0, '#4a148c', '#c56cf0', s);
        // Spinning Quantum Rings above Reactor!
        e.box(-9.5, 11.4, -2.0, 1.6 * s, 0.22, 1.6 * s, '#00f5ff', MAT.NEON, 1, this.time * 2, this.time * 3, 0);
      }

      if (U.floor2_upgrader) {
        const s = this._animScale('floor2_upgrader');
        e.box(-8.0, 7.25 + 2.2 * s, 2.4, 0.85, 4.2 * s, 1.4, '#3c1361', MAT.METAL);
        e.box(-4.0, 7.25 + 2.2 * s, 2.4, 0.85, 4.2 * s, 1.4, '#3c1361', MAT.METAL);
        e.box(-6.0, 7.25 + 4.1 * s, 2.4, 5.1, 0.9 * s, 1.6, '#9b59b6', MAT.STUD);
        e.box(-6.0, 7.25 + 2.3 * s, 2.4, 3.2, 2.8 * s, 0.24, '#ffffff', MAT.RAINBOW, 0.68);
      }

      if (U.floor2_walls) {
        const s = this._animScale('floor2_walls');
        const h = 7.0 * s;
        const cy = 7.25 + h * 0.5;
        e.box(-13.5, cy, 0, 0.65, h, 27.4, '#1e293b', MAT.STUD);
        e.box(13.5, cy, 0, 0.65, h, 27.4, '#1e293b', MAT.STUD);
        e.box(0, cy, -13.5, 27.4, h, 0.65, '#1e293b', MAT.STUD);
        // Futuristic glowing glass panes
        e.box(-13.5, cy, 0, 0.78, 3.6 * s, 20.0, '#38bdf8', MAT.GLASS, 0.48);
        e.box(13.5, cy, 0, 0.78, 3.6 * s, 20.0, '#38bdf8', MAT.GLASS, 0.48);
        // Front Balcony Glass Railings
        e.box(-8.5, 8.2, 13.5, 10.0, 1.7 * s, 0.28, '#38bdf8', MAT.GLASS, 0.52);
        e.box(8.5, 8.2, 13.5, 10.0, 1.7 * s, 0.28, '#38bdf8', MAT.GLASS, 0.52);
        e.box(0, 14.1, 13.5, 27.8, 0.35, 0.5, '#00f5ff', MAT.NEON);
      }

      if (U.super_turret) {
        this._drawTurret(e, 0.0, 7.25, 12.6, this.turrets.super.yaw, '#d980fa', this._animScale('super_turret'), true);
      }

      // --- 8. Rooftop Terrace, Helipad & Spinning 3D Helicopter ---
      if (U.roof_helipad) {
        const s = this._animScale('roof_helipad');
        // Roof Deck Slabs
        e.box(-3.1, 14.05, 0, 21.0 * s, 0.4, 27.6 * s, '#334155', MAT.STUD);
        e.box(10.5, 14.05, 3.2, 6.2 * s, 0.4, 20.8 * s, '#334155', MAT.STUD);
        e.box(10.5, 14.05, -12.5, 6.2 * s, 0.4, 2.2 * s, '#334155', MAT.STUD);
        e.box(12.6, 14.05, -9.3, 2.0 * s, 0.4, 4.2 * s, '#334155', MAT.STUD);

        // Jump Pad 2 (2nd Floor -> Roof)
        e.cyl(9.4, 7.42, -9.2, 1.35, 0.28, '#1e272e', MAT.METAL);
        e.cyl(9.4, 7.56, -9.2, 1.05, 0.14, '#00f5ff', MAT.NEON);

        // Helipad Ring + "H" Marking at (6.5, 14.28, 2.5)
        e.cyl(6.5, 14.28, 2.5, 5.2 * s, 0.12, '#1e293b', MAT.SMOOTH);
        e.box(4.8, 14.36, 2.5, 0.7, 0.08, 4.4 * s, '#ffd43b', MAT.NEON);
        e.box(8.2, 14.36, 2.5, 0.7, 0.08, 4.4 * s, '#ffd43b', MAT.NEON);
        e.box(6.5, 14.36, 2.5, 3.2 * s, 0.08, 0.7, '#ffd43b', MAT.NEON);

        // 3D Blocky Roblox Helicopter!
        const hx = 6.5, hy = 15.65, hz = 2.5;
        // Landing skids
        e.box(hx - 1.3, hy - 1.15, hz, 0.25, 0.2, 4.2 * s, '#1e272e', MAT.METAL);
        e.box(hx + 1.3, hy - 1.15, hz, 0.25, 0.2, 4.2 * s, '#1e272e', MAT.METAL);
        // Cabin body
        e.box(hx, hy, hz, 2.6 * s, 1.9 * s, 4.4 * s, '#00a8ff', MAT.STUD);
        // Cockpit glass
        e.box(hx, hy + 0.15, hz + 1.95 * s, 2.2 * s, 1.1 * s, 0.9 * s, '#7ef9ff', MAT.GLASS, 0.6);
        // Tail boom
        e.box(hx, hy + 0.25, hz - 4.0 * s, 0.65 * s, 0.65 * s, 4.2 * s, '#0097e6', MAT.STUD);
        e.box(hx, hy + 1.0, hz - 5.9 * s, 0.25, 1.6 * s, 0.9 * s, '#ff4757', MAT.STUD);
        // Spinning Main Rotor
        e.cyl(hx, hy + 1.35 * s, hz, 0.22, 0.8 * s, '#2f3640', MAT.METAL);
        e.box(hx, hy + 1.72 * s, hz, 7.6 * s, 0.12, 0.42, '#f5f6fa', MAT.METAL, 1, 0, this.time * 11, 0);
        e.box(hx, hy + 1.72 * s, hz, 0.42, 0.12, 7.6 * s, '#f5f6fa', MAT.METAL, 1, 0, this.time * 11, 0);
        // Spinning Tail Rotor
        e.box(hx + 0.3, hy + 1.0, hz - 5.9 * s, 0.1, 1.8 * s, 0.25, '#ffd43b', MAT.NEON, 1, this.time * 16, 0, 0);
      }

      // --- 9. Giant Space Rocket + Golden Champion Trophy ---
      if (U.mega_rocket) {
        const s = this._animScale('mega_rocket');
        const rx = -5.5, ry = 14.25, rz = -4.0;
        // Launchpad
        e.box(rx, ry + 0.25, rz, 7.5 * s, 0.5, 7.5 * s, '#475569', MAT.STUD);
        // Rocket body
        e.cyl(rx, ry + 5.2 * s, rz, 1.9 * s, 8.8 * s, '#f8fafc', MAT.SMOOTH);
        e.cyl(rx, ry + 6.5 * s, rz, 1.96 * s, 1.2 * s, '#ef4444', MAT.SMOOTH);
        // Nose Cone
        e.cone(rx, ry + 11.4 * s, rz, 1.9 * s, 3.6 * s, '#ef4444', MAT.SMOOTH);
        // Window
        e.cyl(rx, ry + 7.2 * s, rz + 1.75 * s, 0.65 * s, 0.35, '#38bdf8', MAT.NEON, 1, Math.PI / 2, 0, 0);
        // 4 Fins
        e.box(rx - 2.2 * s, ry + 2.0 * s, rz, 1.4 * s, 2.8 * s, 0.35, '#ef4444', MAT.STUD);
        e.box(rx + 2.2 * s, ry + 2.0 * s, rz, 1.4 * s, 2.8 * s, 0.35, '#ef4444', MAT.STUD);
        e.box(rx, ry + 2.0 * s, rz - 2.2 * s, 0.35, 2.8 * s, 1.4 * s, '#ef4444', MAT.STUD);
        e.box(rx, ry + 2.0 * s, rz + 2.2 * s, 0.35, 2.8 * s, 1.4 * s, '#ef4444', MAT.STUD);
        // Glowing Engine Thruster Flame
        const flameH = 1.6 + 0.4 * Math.sin(this.time * 24);
        e.cone(rx, ry + 0.6, rz, 1.2 * s, flameH, '#ff9f1a', MAT.NEON, 0.9, Math.PI, 0, 0);

        // Golden Champion Trophy Pedestal at (0, 14.25, 5.8)
        e.box(0, ry + 0.75 * s, 5.8, 2.6 * s, 1.5 * s, 2.6 * s, '#1e293b', MAT.STUD);
        const ty = ry + 2.6 + Math.sin(this.time * 3) * 0.2;
        e.cyl(0, ty - 0.5, 5.8, 0.45, 0.9, '#ffd43b', MAT.METAL, 1, 0, this.time * 1.5, 0);
        e.cyl(0, ty + 0.35, 5.8, 0.95, 1.1, '#ffd43b', MAT.METAL, 1, 0, this.time * 1.5, 0);
        e.box(0, ty + 1.25, 5.8, 0.7, 0.7, 0.7, '#ffffff', MAT.RAINBOW, 1, this.time * 2, this.time * 2.5, 0);
      }
    }

    _drawDropper(e, x, floorY, z, bodyCol, accentCol, s, rainbow = false) {
      // Main tower
      e.box(x, floorY + 1.5 * s, z, 2.0 * s, 3.0 * s, 1.6 * s, bodyCol, MAT.STUD);
      // Neon stripe
      e.box(x + 0.5, floorY + 2.1 * s, z, 1.2 * s, 0.45 * s, 1.7 * s, accentCol, rainbow ? MAT.RAINBOW : MAT.NEON);
      // Spout reaching over the conveyor
      e.box(x + 2.1 * s, floorY + 2.55 * s, z, 3.0 * s, 0.7 * s, 0.9 * s, bodyCol, MAT.METAL);
      e.cyl(x + 3.45 * s, floorY + 2.15 * s, z, 0.45 * s, 0.55 * s, accentCol, rainbow ? MAT.RAINBOW : MAT.NEON);
    }

    _drawGearPedestal(e, x, floorY, z, col, s) {
      e.box(x, floorY + 0.65 * s, z, 2.0 * s, 1.3 * s, 2.0 * s, '#222f3e', MAT.STUD);
      e.box(x, floorY + 1.35 * s, z, 1.6 * s, 0.16, 1.6 * s, col, MAT.NEON);
      // Floating spinning gear crystal icon
      const gy = floorY + 2.35 + Math.sin(this.time * 3.5 + z) * 0.22;
      e.box(x, gy, z, 0.85 * s, 0.85 * s, 0.85 * s, col, MAT.NEON, 1, this.time * 1.4, this.time * 2.2, 0);
    }

    _drawTurret(e, x, floorY, z, yaw, glowCol, s, isSuper) {
      const h = isSuper ? 1.5 : 3.8;
      // Armored pillar
      e.box(x, floorY + (h * 0.5) * s, z, (isSuper ? 2.8 : 2.1) * s, h * s, (isSuper ? 2.8 : 2.1) * s, '#2f3640', MAT.STUD);
      const topY = floorY + h * s + 0.55 * s;
      // Rotating head
      e.box(x, topY, z, (isSuper ? 2.0 : 1.4) * s, 1.0 * s, (isSuper ? 2.2 : 1.6) * s, '#1e272e', MAT.METAL, 1, 0, yaw, 0);
      e.box(x, topY + 0.55 * s, z, 0.8 * s, 0.25, 0.8 * s, glowCol, MAT.NEON, 1, 0, yaw, 0);
      // Barrels pointing forward along yaw
      const fx = Math.sin(yaw), fz = Math.cos(yaw);
      const rx = Math.cos(yaw), rz = -Math.sin(yaw);
      if (isSuper) {
        for (const side of [-0.55, 0.55]) {
          e.box(x + fx * 1.7 + rx * side, topY, z + fz * 1.7 + rz * side, 0.34, 0.34, 2.2 * s, glowCol, MAT.NEON, 1, 0, yaw, 0);
        }
      } else {
        e.box(x + fx * 1.35, topY, z + fz * 1.35, 0.32, 0.32, 1.7 * s, glowCol, MAT.NEON, 1, 0, yaw, 0);
      }
    }

    _drawPadsAndBeacon(e) {
      const recommended = this.getNextRecommendedPad();

      for (const item of window.TYCOON_ITEMS) {
        if (!this.isItemAvailable(item)) continue;
        const [px, py, pz] = item.pad;
        const canBuy = this.state.cash >= item.cost;
        const pulse = canBuy ? (1 + 0.06 * Math.sin(this.time * 6.5)) : 1.0;

        // Dark frame base
        e.box(px, py + 0.06, pz, 2.75, 0.12, 2.75, '#1e272e', MAT.SMOOTH);
        // Glowing Green (affordable) or Red (locked) Roblox Tycoon Button!
        const padCol = canBuy ? '#1dd1a1' : '#ee5253';
        e.box(px, py + 0.17, pz, 2.25 * pulse, 0.18, 2.25 * pulse, padCol, MAT.NEON);

        // Tall vertical guiding light beam on the recommended pad!
        if (recommended && recommended.id === item.id) {
          const beamCol = canBuy ? '#2eff9b' : '#ffdd59';
          e.cyl(px, py + 7.5, pz, 0.45, 14.5, beamCol, MAT.NEON, 0.24, 0, 0, 0, false);
        }
      }
    }

    _drawCubes(e) {
      for (const c of this.cubes) {
        e.box(c.x, c.y, c.z, c.size, c.size, c.size, c.color, c.mat, 1, 0, c.rot, 0);
      }
    }

    _drawEnemies(e) {
      for (const bot of this.enemies) {
        if (bot.isFinalBoss) {
          if (bot.bossType && bot.bossType.startsWith('boss_')) this._drawLegendBoss(e, bot, bot.bossType);
          else if (bot.bossType === 'secret_cr7') this._drawSecretCr7Boss(e, bot);
          else if (bot.bossType === 'secret_adm') this._drawSecretAdmBoss(e, bot);
          else if (bot.bossType === 'secret_hyper') this._drawSecretHyperBoss(e, bot);
          else if (bot.bossType === 'secret_goat') this._drawSecretGoatBoss(e, bot);
          else if (bot.bossType === 'secret_icon') this._drawSecretIconBoss(e, bot);
          else if (bot.bossType === 'secret_void') this._drawSecretVoidBoss(e, bot);
          else if (bot.bossType === 'secret_dragon') this._drawSecretDragonBoss(e, bot);
          else if (bot.bossType === 'secret_eclipse') this._drawSecretEclipseBoss(e, bot);
          else if (bot.bossType === 'volcano') this._drawVolcanoBoss(e, bot);
          else if (bot.bossType === 'glacial') this._drawGlacialBoss(e, bot);
          else this._drawFinalBoss(e, bot);
          continue;
        }
        const s = bot.scale;
        const flash = bot.hitFlash > 0;
        const mk = bot.minionKind;
        const bodyCol = flash ? '#ffffff' : (
          mk === 'cr7' ? '#d50000' :
          mk === 'adm' ? '#06140c' :
          mk === 'hyper' ? '#12062b' :
          mk === 'goat' ? '#f5f5f5' :
          mk === 'icon' ? '#00e5ff' :
          mk === 'void' ? '#160829' :
          mk === 'magma' ? '#d84315' :
          mk === 'frost' ? '#00b0ff' :
          bot.isSpecter ? '#3d1c63' :
          (bot.isBoss ? '#6c13a8' : '#c0392b')
        );
        const limbCol = flash ? '#ffffff' : (mk === 'cr7' ? '#00a846' : (mk === 'adm' ? '#00ff66' : (mk === 'hyper' ? '#ff00ff' : (mk === 'goat' ? '#ffd740' : (mk === 'icon' ? '#ffd740' : (mk === 'void' ? '#0b0416' : (mk === 'magma' ? '#261410' : (mk === 'frost' ? '#e1f5fe' : (bot.isSpecter ? '#24103d' : '#2c3e50')))))))));
        const eyeCol = mk === 'cr7' ? '#ffd740' : (mk === 'adm' ? '#ffd740' : (mk === 'hyper' ? '#00f5ff' : (mk === 'goat' ? '#ffd740' : (mk === 'icon' ? '#ffffff' : (mk === 'void' ? '#ffd740' : (mk === 'magma' ? '#ffd740' : (mk === 'frost' ? '#ffffff' : (bot.isSpecter ? '#d79eff' : '#ff3838'))))))));
        const swing = Math.sin(bot.phase) * 0.55;
        const yaw = bot.yaw !== undefined ? bot.yaw : Math.PI;
        const fx = Math.sin(yaw), fz = Math.cos(yaw);
        const rx = Math.cos(yaw), rz = -Math.sin(yaw);
        const bpart = (lx, ly, lz, sx, sy, sz, col, mat, pitch = 0) => {
          e.box(bot.x + rx * lx + fx * lz, bot.y + ly, bot.z + rz * lx + fz * lz, sx, sy, sz, col, mat, 1, pitch, yaw, 0);
        };

        // Legs
        bpart(-0.32 * s, 0.55 * s, 0, 0.48 * s, 1.1 * s, 0.5 * s, limbCol, MAT.SMOOTH, swing);
        bpart( 0.32 * s, 0.55 * s, 0, 0.48 * s, 1.1 * s, 0.5 * s, limbCol, MAT.SMOOTH, -swing);
        // Torso
        bpart(0, 1.65 * s, 0, 1.25 * s, 1.2 * s, 0.72 * s, bodyCol, (mk === 'void' || mk === 'hyper' || mk === 'adm') ? MAT.METAL : MAT.STUD);
        // Glowing Chest Core
        const coreCol = mk === 'adm' ? '#00ff66' : (mk === 'hyper' ? '#00f5ff' : (mk === 'void' ? '#ff4df0' : (mk === 'magma' ? '#ff9100' : (mk === 'frost' ? '#80ffff' : (bot.isSpecter ? '#c77dff' : '#ffdd59')))));
        bpart(0, 1.65 * s, 0.38 * s, 0.45 * s, 0.45 * s, 0.12, coreCol, (mk === 'void' || mk === 'hyper' || mk === 'adm') ? MAT.RAINBOW : MAT.NEON);
        // Arms
        bpart(-0.85 * s, 1.6 * s, 0, 0.4 * s, 1.05 * s, 0.45 * s, limbCol, MAT.SMOOTH, -swing);
        bpart( 0.85 * s, 1.6 * s, 0, 0.4 * s, 1.05 * s, 0.45 * s, limbCol, MAT.SMOOTH, swing);
        // Head + Glowing Eyes
        bpart(0, 2.65 * s, 0, 0.92 * s, 0.85 * s, 0.88 * s, mk === 'adm' ? '#04120a' : (mk === 'hyper' ? '#0e0524' : (mk === 'void' ? '#1c0c34' : (mk === 'frost' ? '#40c4ff' : (mk === 'magma' ? '#3e2723' : (bot.isSpecter ? '#4f5666' : '#34495e'))))), MAT.METAL);
        bpart(0, 2.72 * s, 0.45 * s, 0.72 * s, 0.24 * s, 0.1, eyeCol, MAT.NEON);
        // Crown / Horns / Antenna
        if (bot.isBoss) {
          bpart(0, 3.25 * s, 0, 0.95 * s, 0.35 * s, 0.95 * s, '#ffd43b', MAT.NEON);
        } else if (mk === 'adm' || mk === 'hyper' || mk === 'void' || mk === 'magma' || mk === 'frost' || bot.isSpecter) {
          bpart(-0.42 * s, 3.25 * s, 0, 0.2 * s, 0.7 * s, 0.2 * s, coreCol, MAT.NEON);
          bpart( 0.42 * s, 3.25 * s, 0, 0.2 * s, 0.7 * s, 0.2 * s, coreCol, MAT.NEON);
        } else {
          e.cyl(bot.x, bot.y + 3.25 * s, bot.z, 0.08 * s, 0.5 * s, '#ff3838', MAT.NEON);
        }
      }
    }

    // --- SECRET BOSS: Colossal 3D Entidade do Vazio (6 Rainbow Wings + Dual Chaos Swords + Cosmic Eye!) ---
    _drawSecretVoidBoss(e, boss) {
      const s = boss.scale;
      const yaw = boss.yaw || Math.PI;
      const fx = Math.sin(yaw), fz = Math.cos(yaw);
      const rx = Math.cos(yaw), rz = -Math.sin(yaw);
      const flash = boss.hitFlash > 0;
      const casting = !!boss.casting;
      const swing = casting ? 0 : Math.sin(boss.phase) * 0.35;

      const voidBlack = flash ? '#ffffff' : '#0f061d';
      const gold = '#ffd740';
      const part = (lx, ly, lz, sx, sy, sz, col, mat, pitch = 0, roll = 0, alpha = 1) => {
        const wx = boss.x + (rx * lx + fx * lz) * s;
        const wy = boss.y + ly * s;
        const wz = boss.z + (rz * lx + fz * lz) * s;
        e.box(wx, wy, wz, sx * s, sy * s, sz * s, col, mat, alpha, pitch, yaw, roll);
      };

      // Dual Counter-Rotating Planetary Chaos Rings + 8 Orbiting Prismatic Orbs (scales cleanly for Boss & Player Skin!)
      const rs = s / 2.85;
      e.cyl(boss.x, boss.y + 5.2 * rs, boss.z, 5.4 * rs, 0.22 * rs, gold, MAT.NEON, 0.9, 0.48, this.time * 2.1, 0, false);
      e.cyl(boss.x, boss.y + 5.2 * rs, boss.z, 5.4 * rs, 0.22 * rs, '#00f5ff', MAT.NEON, 0.9, -0.48, -this.time * 2.1, 0, false);
      const orbCols = ['#ff1744', '#ff9100', '#ffd740', '#00e676', '#00e5ff', '#2979ff', '#d500f9', '#ffffff'];
      for (let i = 0; i < 8; i++) {
        const a = this.time * 2.6 + (i / 8) * Math.PI * 2;
        e.box(
          boss.x + Math.cos(a) * 5.2 * rs,
          boss.y + (3.0 + Math.sin(this.time * 4 + i) * 1.4) * rs,
          boss.z + Math.sin(a) * 5.2 * rs,
          0.72 * rs, 0.72 * rs, 0.72 * rs, orbCols[i], MAT.NEON, 1, a, a, 0, false
        );
      }

      // Colossal Void Armor Legs & Rainbow-Core Torso
      part(-0.40, 0.62, 0, 0.66, 1.24, 0.70, voidBlack, MAT.METAL, swing);
      part( 0.40, 0.62, 0, 0.66, 1.24, 0.70, voidBlack, MAT.METAL, -swing);
      part(0, 1.88, 0, 1.72, 1.52, 1.02, voidBlack, MAT.METAL);
      part(0, 1.92, 0.54, 0.96, 0.96, 0.20, '#ffffff', MAT.RAINBOW, 0, 0.785);
      part(0, 1.92, 0.60, 0.44, 0.44, 0.16, gold, MAT.NEON, 0, 0.785);

      // 6 GIANT FLAPPING RAINBOW-VOID ANGEL/DRAGON WINGS!
      const flap = Math.sin(this.time * 6.0) * 0.24;
      for (const [wy, wl, baseR] of [[2.85, 2.4, 0.45], [2.15, 2.1, 0.18], [1.45, 1.7, -0.10]]) {
        part(-1.85, wy, -0.62, wl, 0.68, 0.18, '#ffffff', MAT.RAINBOW, 0.12, baseR + flap, 0.92);
        part( 1.85, wy, -0.62, wl, 0.68, 0.18, '#ffffff', MAT.RAINBOW, 0.12, -baseR - flap, 0.92);
      }

      // Arms + DUAL RAINBOW-GOLD CHAOS GREATSWORDS!
      const armL = casting ? -2.25 : -swing;
      const armR = casting ? -2.25 : swing;
      part(-1.26, 2.48, 0, 1.0, 0.54, 1.06, gold, MAT.METAL, 0, 0.28);
      part( 1.26, 2.48, 0, 1.0, 0.54, 1.06, gold, MAT.METAL, 0, -0.28);
      part(-1.16, 1.72, 0, 0.58, 1.24, 0.62, voidBlack, MAT.METAL, armL);
      part( 1.16, 1.72, 0, 0.58, 1.24, 0.62, voidBlack, MAT.METAL, armR);
      for (const side of [-1, 1]) {
        const sp = (side === 1 ? armR : armL) - 0.35;
        part(side * 1.28, 1.32, 0.72, 0.75, 0.22, 0.20, gold, MAT.METAL, sp);
        part(side * 1.28, 1.82, 2.05, 0.18, 0.45, 2.75, '#ffffff', MAT.RAINBOW, sp);
      }

      // Horned Void Helmet + Giant Floating All-Seeing Cosmic Eye Above Crown!
      part(0, 3.04, 0, 0.96, 0.92, 0.94, voidBlack, MAT.METAL);
      part(0, 3.06, 0.50, 0.78, 0.26, 0.10, gold, MAT.NEON);
      part(-0.62, 3.85, 0, 0.26, 1.45, 0.26, gold, MAT.NEON, -0.15, 0.30);
      part( 0.62, 3.85, 0, 0.26, 1.45, 0.26, gold, MAT.NEON, -0.15, -0.30);
      // Floating Cosmic All-Seeing Eye!
      part(0, 4.35 + Math.sin(this.time * 4) * 0.15, 0, 0.92, 0.62, 0.42, '#ffffff', MAT.RAINBOW);
      part(0, 4.35 + Math.sin(this.time * 4) * 0.15, 0.24, 0.32, 0.32, 0.12, '#0f061d', MAT.SMOOTH);

      if (boss.shieldTimer > 0) {
        e.box(boss.x, 5.2, boss.z, 8.2, 11.4, 8.2, '#ffffff', MAT.RAINBOW, 0.30, 0, this.time * 2.0, 0, false);
      }
      if (casting && boss.casting.type === 'summon') {
        e.cyl(boss.x, 14, boss.z, 1.8, 28, '#ffd740', MAT.NEON, 0.38, 0, 0, 0, false);
      }
    }

    // --- SECRET BOSS #2: Colossal 3D Dragão Galáctico Supremo (Cyber-Lightning Dragon Titan!) ---
    _drawSecretDragonBoss(e, boss) {
      const s = boss.scale;
      const yaw = boss.yaw || Math.PI;
      const fx = Math.sin(yaw), fz = Math.cos(yaw);
      const rx = Math.cos(yaw), rz = -Math.sin(yaw);
      const flash = boss.hitFlash > 0;
      const casting = !!boss.casting;
      const swing = casting ? 0 : Math.sin(boss.phase) * 0.36;

      const navy = flash ? '#ffffff' : '#0b2242';
      const cyan = '#00f5ff';
      const gold = '#ffe44d';
      const part = (lx, ly, lz, sx, sy, sz, col, mat, pitch = 0, roll = 0, alpha = 1) => {
        const wx = boss.x + (rx * lx + fx * lz) * s;
        const wy = boss.y + ly * s;
        const wz = boss.z + (rz * lx + fz * lz) * s;
        e.box(wx, wy, wz, sx * s, sy * s, sz * s, col, mat, alpha, pitch, yaw, roll);
      };

      // 10 Orbiting Golden-Cyan Lightning Bolts (scales cleanly for Boss & Player Skin!)
      const drs = s / 2.95;
      for (let i = 0; i < 10; i++) {
        const a = this.time * 3.1 + (i / 10) * Math.PI * 2;
        e.box(
          boss.x + Math.cos(a) * 5.4 * drs,
          boss.y + (2.8 + Math.sin(this.time * 5 + i) * 1.6) * drs,
          boss.z + Math.sin(a) * 5.4 * drs,
          0.34 * drs, 1.55 * drs, 0.34 * drs, i % 2 === 0 ? cyan : gold, MAT.NEON, 0.92, 0.25, a, 0.25, false
        );
      }

      // Armored Dragon Legs & Glowing Electric Plasma Chest Core
      part(-0.42, 0.62, 0, 0.68, 1.24, 0.72, navy, MAT.METAL, swing);
      part( 0.42, 0.62, 0, 0.68, 1.24, 0.72, navy, MAT.METAL, -swing);
      part(0, 1.88, 0, 1.76, 1.52, 1.05, navy, MAT.METAL);
      part(0, 1.92, 0.56, 0.96, 0.96, 0.20, cyan, MAT.NEON, 0, this.time * 2.2);
      part(0, 1.92, 0.62, 0.48, 0.48, 0.16, gold, MAT.NEON, 0, -this.time * 2.2);

      // Swaying Spiked Cyber-Dragon Tail!
      const tailWag = Math.sin(this.time * 4.2) * 0.35;
      part(0, 1.10, -1.15, 0.55, 0.55, 1.85, navy, MAT.METAL, 0.25, tailWag);
      part(0, 1.35, -2.10, 0.42, 0.42, 1.25, cyan, MAT.NEON, 0.35, tailWag * 1.4);

      // 6 Colossal Cyan-Gold Cyber-Dragon Wings!
      const flap = Math.sin(this.time * 6.2) * 0.25;
      for (const [wy, wl, baseR, col] of [[2.88, 2.55, 0.46, cyan], [2.15, 2.15, 0.20, gold], [1.48, 1.75, -0.06, cyan]]) {
        part(-1.95, wy, -0.62, wl, 0.66, 0.18, col, MAT.NEON, 0.12, baseR + flap, 0.92);
        part( 1.95, wy, -0.62, wl, 0.66, 0.18, col, MAT.NEON, 0.12, -baseR - flap, 0.92);
      }

      // Dragon Arms + Colossal Thunder Trident!
      const armL = casting ? -2.25 : -swing;
      const armR = casting ? -2.35 : swing;
      part(-1.28, 2.48, 0, 1.04, 0.56, 1.08, cyan, MAT.METAL, 0, 0.28);
      part( 1.28, 2.48, 0, 1.04, 0.56, 1.08, cyan, MAT.METAL, 0, -0.28);
      part(-1.18, 1.72, 0, 0.58, 1.24, 0.62, navy, MAT.METAL, armL);
      part( 1.18, 1.72, 0, 0.58, 1.24, 0.62, navy, MAT.METAL, armR);
      const triP = armR - 0.3;
      part(1.30, 1.65, 0.95, 0.18, 0.18, 3.2, gold, MAT.METAL, triP);
      part(1.30, 2.18, 2.45, 1.25, 0.22, 0.22, gold, MAT.NEON, triP);
      part(1.30, 2.38, 2.95, 0.20, 0.20, 1.15, cyan, MAT.NEON, triP);
      part(0.82, 2.30, 2.82, 0.16, 0.16, 0.85, gold, MAT.NEON, triP);
      part(1.78, 2.30, 2.82, 0.16, 0.16, 0.85, gold, MAT.NEON, triP);

      // Horned Cyber-Dragon Helmet + Snout + Giant Twin Lightning Horns!
      part(0, 3.04, 0, 0.98, 0.92, 0.98, navy, MAT.METAL);
      part(0, 2.92, 0.62, 0.72, 0.52, 0.64, navy, MAT.METAL); // Dragon snout
      part(-0.26, 3.12, 0.54, 0.28, 0.18, 0.10, gold, MAT.NEON);
      part( 0.26, 3.12, 0.54, 0.28, 0.18, 0.10, gold, MAT.NEON);
      part(-0.68, 3.92, -0.15, 0.28, 1.65, 0.28, cyan, MAT.NEON, -0.25, 0.34);
      part( 0.68, 3.92, -0.15, 0.28, 1.65, 0.28, cyan, MAT.NEON, -0.25, -0.34);

      if (boss.shieldTimer > 0) {
        e.box(boss.x, 5.4, boss.z, 8.4, 11.8, 8.4, cyan, MAT.GLASS, 0.32, 0, this.time * 2.2, 0, false);
      }
      if (casting && boss.casting.type === 'summon') {
        e.cyl(boss.x, 14, boss.z, 1.9, 28, cyan, MAT.NEON, 0.38, 0, 0, 0, false);
      }
    }

    // --- SECRET BOSS #3: Colossal 3D Imperador Eclipse (Sun & Moon Deity — Biggest Boss in the Game!) ---
    _drawSecretEclipseBoss(e, boss) {
      const s = boss.scale;
      const yaw = boss.yaw || Math.PI;
      const fx = Math.sin(yaw), fz = Math.cos(yaw);
      const rx = Math.cos(yaw), rz = -Math.sin(yaw);
      const flash = boss.hitFlash > 0;
      const casting = !!boss.casting;
      const swing = casting ? 0 : Math.sin(boss.phase) * 0.32;

      const sunGold = flash ? '#ffffff' : '#ffab00';
      const sunFire = '#ff6d00';
      const moonVoid = flash ? '#ffffff' : '#1b0c30';
      const moonCyan = '#00e5ff';
      const moonPurple = '#b366ff';

      const part = (lx, ly, lz, sx, sy, sz, col, mat, pitch = 0, roll = 0, alpha = 1) => {
        const wx = boss.x + (rx * lx + fx * lz) * s;
        const wy = boss.y + ly * s;
        const wz = boss.z + (rz * lx + fz * lz) * s;
        e.box(wx, wy, wz, sx * s, sy * s, sz * s, col, mat, alpha, pitch, yaw, roll);
      };

      // 12 Orbiting Mini Suns & Moons + Giant Vertical Solar Eclipse Halo (scales cleanly for Boss & Player Skin!)
      const ers = s / 3.10;
      for (let i = 0; i < 12; i++) {
        const a = -this.time * 2.2 + (i / 12) * Math.PI * 2;
        const isSun = i % 2 === 0;
        e.box(
          boss.x + Math.cos(a) * 5.8 * ers,
          boss.y + (3.2 + Math.sin(this.time * 4 + i) * 1.8) * ers,
          boss.z + Math.sin(a) * 5.8 * ers,
          0.78 * ers, 0.78 * ers, 0.78 * ers, isSun ? sunGold : moonCyan, MAT.NEON, 1, a, a, 0, false
        );
      }

      // Giant Vertical Solar Eclipse Halo Ring + Dark Moon Disc Spinning Behind His Head!
      e.cyl(boss.x - fx * 1.4 * ers, boss.y + 9.8 * ers, boss.z - fz * 1.4 * ers, 4.4 * ers, 0.24 * ers, sunGold, MAT.NEON, 0.92, Math.PI / 2, yaw, this.time * 1.5, false);
      e.cyl(boss.x - fx * 1.2 * ers, boss.y + 9.8 * ers, boss.z - fz * 1.2 * ers, 3.2 * ers, 0.20 * ers, moonVoid, MAT.SMOOTH, 0.96, Math.PI / 2, yaw, 0, false);

      // Half-Sun (Left) / Half-Moon (Right) Celestial Armor!
      part(-0.42, 0.62, 0, 0.68, 1.24, 0.72, sunGold, MAT.METAL, swing);
      part( 0.42, 0.62, 0, 0.68, 1.24, 0.72, moonVoid, MAT.METAL, -swing);
      part(-0.44, 1.88, 0, 0.90, 1.54, 1.06, sunGold, MAT.METAL);
      part( 0.44, 1.88, 0, 0.90, 1.54, 1.06, moonVoid, MAT.METAL);
      // Blazing Eclipse Core in Center of Chest!
      part(0, 1.92, 0.56, 0.96, 0.96, 0.22, sunFire, MAT.NEON, 0, 0.785);
      part(0, 1.92, 0.64, 0.58, 0.58, 0.16, moonVoid, MAT.SMOOTH, 0, 0.785);

      // Asymmetric Giant Solar Flame Wings (Left) & Lunar Cosmic Wings (Right)!
      const flap = Math.sin(this.time * 5.5) * 0.24;
      for (const [wy, wl, baseR] of [[2.95, 2.75, 0.48], [2.18, 2.35, 0.20], [1.45, 1.95, -0.08]]) {
        part(-2.05, wy, -0.62, wl, 0.72, 0.18, sunGold, MAT.NEON, 0.12, baseR + flap, 0.92);
        part( 2.05, wy, -0.62, wl, 0.72, 0.18, moonPurple, MAT.NEON, 0.12, -baseR - flap, 0.92);
      }

      // Arms + Dual Sun & Moon Weapons!
      const armL = casting ? -2.25 : -swing;
      const armR = casting ? -2.25 : swing;
      part(-1.32, 2.50, 0, 1.06, 0.58, 1.10, sunFire, MAT.NEON, 0, 0.28);
      part( 1.32, 2.50, 0, 1.06, 0.58, 1.10, moonCyan, MAT.NEON, 0, -0.28);
      part(-1.20, 1.72, 0, 0.60, 1.26, 0.64, sunGold, MAT.METAL, armL);
      part( 1.20, 1.72, 0, 0.60, 1.26, 0.64, moonVoid, MAT.METAL, armR);
      // Left: Solar Flame Greatsword | Right: Lunar Eclipse Scythe!
      part(-1.34, 1.85, 2.15, 0.22, 0.50, 2.95, sunFire, MAT.NEON, armL - 0.35);
      part( 1.34, 1.85, 2.15, 0.20, 0.20, 3.05, moonCyan, MAT.NEON, armR - 0.35);
      part( 1.34, 2.45, 3.15, 1.35, 0.38, 0.28, moonPurple, MAT.NEON, armR - 0.35);

      // Crowned Eclipse Mask Helmet!
      part(-0.26, 3.06, 0, 0.50, 0.92, 0.96, sunGold, MAT.METAL);
      part( 0.26, 3.06, 0, 0.50, 0.92, 0.96, moonVoid, MAT.METAL);
      part(-0.24, 3.10, 0.50, 0.28, 0.18, 0.10, '#ffffff', MAT.NEON);
      part( 0.24, 3.10, 0.50, 0.28, 0.18, 0.10, moonCyan, MAT.NEON);
      part(0, 3.74, 0, 1.12, 0.45, 1.12, sunGold, MAT.NEON);

      if (boss.shieldTimer > 0) {
        e.box(boss.x, 5.8, boss.z, 9.0, 12.6, 9.0, sunGold, MAT.GLASS, 0.30, 0, this.time * 1.8, 0, false);
      }
      if (casting && boss.casting.type === 'summon') {
        e.cyl(boss.x, 15, boss.z, 2.0, 30, sunGold, MAT.NEON, 0.38, 0, 0, 0, false);
      }
    }

    // --- ULTIMATE BOSS SECRETO ICON: Soberano ICON (Diamond-Gold Colossus + 3 Holographic Rings + 6 Wings + 14 Stars!) ---
    _drawSecretIconBoss(e, boss) {
      const s = boss.scale;
      const yaw = boss.yaw || Math.PI;
      const fx = Math.sin(yaw), fz = Math.cos(yaw);
      const rx = Math.cos(yaw), rz = -Math.sin(yaw);
      const flash = boss.hitFlash > 0;
      const casting = !!boss.casting;
      const swing = casting ? 0 : Math.sin(boss.phase) * 0.32;
      const irs = s / 3.35;

      const plat = flash ? '#ffffff' : '#e8f7ff';
      const cyan = '#00f5ff';
      const gold = '#ffd740';
      const deepBlue = flash ? '#ffffff' : '#06305c';

      const part = (lx, ly, lz, sx, sy, sz, col, mat, pitch = 0, roll = 0, alpha = 1) => {
        const wx = boss.x + (rx * lx + fx * lz) * s;
        const wy = boss.y + ly * s;
        const wz = boss.z + (rz * lx + fz * lz) * s;
        e.box(wx, wy, wz, sx * s, sy * s, sz * s, col, mat, alpha, pitch, yaw, roll);
      };

      // 3 Giant Interlocking Holographic ICON Rings + 14 Orbiting Diamond Stars!
      e.cyl(boss.x, boss.y + 6.2 * irs, boss.z, 6.4 * irs, 0.24 * irs, cyan, MAT.NEON, 0.92, 0.52, this.time * 2.4, 0, false);
      e.cyl(boss.x, boss.y + 6.2 * irs, boss.z, 6.4 * irs, 0.24 * irs, gold, MAT.NEON, 0.92, -0.52, -this.time * 2.4, 0, false);
      e.cyl(boss.x, boss.y + 12.2 * irs, boss.z, 3.6 * irs, 0.22 * irs, '#ffffff', MAT.NEON, 0.95, 0.12, this.time * 3.2, 0, false);
      for (let i = 0; i < 14; i++) {
        const a = this.time * 2.8 + (i / 14) * Math.PI * 2;
        const oCol = i % 3 === 0 ? cyan : (i % 3 === 1 ? gold : '#ffffff');
        e.box(
          boss.x + Math.cos(a) * 6.5 * irs,
          boss.y + (3.6 + Math.sin(this.time * 4.5 + i) * 2.0) * irs,
          boss.z + Math.sin(a) * 6.5 * irs,
          0.72 * irs, 0.72 * irs, 0.72 * irs, oCol, MAT.NEON, 1, a, a, 0.785, false
        );
      }

      // Sovereign Platinum-Diamond-Gold Armor!
      part(-0.42, 0.62, 0, 0.68, 1.24, 0.72, deepBlue, MAT.METAL, swing);
      part( 0.42, 0.62, 0, 0.68, 1.24, 0.72, deepBlue, MAT.METAL, -swing);
      part(0, 1.88, 0, 1.78, 1.56, 1.08, plat, MAT.METAL);
      part(0, 1.92, 0.58, 1.05, 1.05, 0.22, cyan, MAT.NEON, 0, 0.785);
      part(0, 1.92, 0.66, 0.54, 0.54, 0.16, '#ffffff', MAT.RAINBOW, 0, 0.785);

      // 6 Giant Celestial Diamond-Gold-Rainbow ICON Wings!
      const flap = Math.sin(this.time * 6.2) * 0.25;
      for (const [wy, wl, baseR, col, mat] of [
        [3.0, 2.85, 0.50, cyan, MAT.NEON],
        [2.2, 2.45, 0.20, '#ffffff', MAT.RAINBOW],
        [1.45, 2.0, -0.08, gold, MAT.NEON]
      ]) {
        part(-2.12, wy, -0.62, wl, 0.72, 0.18, col, mat, 0.12, baseR + flap, 0.94);
        part( 2.12, wy, -0.62, wl, 0.72, 0.18, col, mat, 0.12, -baseR - flap, 0.94);
      }

      // Arms + TWIN SOVEREIGN ICON SCEPTERS!
      const armL = casting ? -2.25 : -swing;
      const armR = casting ? -2.25 : swing;
      part(-1.34, 2.52, 0, 1.08, 0.58, 1.12, gold, MAT.METAL, 0, 0.28);
      part( 1.34, 2.52, 0, 1.08, 0.58, 1.12, gold, MAT.METAL, 0, -0.28);
      part(-1.22, 1.72, 0, 0.60, 1.26, 0.64, plat, MAT.METAL, armL);
      part( 1.22, 1.72, 0, 0.60, 1.26, 0.64, plat, MAT.METAL, armR);
      for (const side of [-1, 1]) {
        const sp = (side === 1 ? armR : armL) - 0.35;
        part(side * 1.36, 1.72, 1.25, 0.20, 0.20, 3.1, gold, MAT.METAL, sp);
        part(side * 1.36, 2.28, 2.65, 0.95, 0.95, 0.34, cyan, MAT.NEON, sp);
        part(side * 1.36, 2.32, 2.75, 0.58, 0.58, 0.58, '#ffffff', MAT.RAINBOW, this.time * 3);
      }

      // Royal ICON Helmet + Floating Giant Spinning Diamond ICON Crown!
      part(0, 3.08, 0, 0.98, 0.94, 0.96, plat, MAT.METAL);
      part(0, 3.10, 0.50, 0.80, 0.26, 0.10, cyan, MAT.NEON);
      part(0, 3.74, 0, 1.12, 0.42, 1.12, gold, MAT.METAL);
      part(0, 4.48 + Math.sin(this.time * 4.5) * 0.15, 0, 0.92, 0.92, 0.92, '#ffffff', MAT.RAINBOW, 0, 0.785);

      if (boss.shieldTimer > 0) {
        e.box(boss.x, 6.2, boss.z, 9.6, 13.6, 9.6, cyan, MAT.GLASS, 0.32, 0, this.time * 2.2, 0, false);
      }
      if (casting && boss.casting.type === 'summon') {
        e.cyl(boss.x, 16, boss.z, 2.2, 32, cyan, MAT.NEON, 0.4, 0, 0, 0, false);
      }
    }

    // --- 🐐 BOSS CABRA SUPREMA (GOAT TITAN: Curved Gold Ram Horns, Goatee, Giant Neck Bell & Golden Wings!) ---
    _drawSecretGoatBoss(e, boss) {
      const s = boss.scale;
      const yaw = boss.yaw || Math.PI;
      const fx = Math.sin(yaw), fz = Math.cos(yaw);
      const rx = Math.cos(yaw), rz = -Math.sin(yaw);
      const flash = boss.hitFlash > 0;
      const casting = !!boss.casting;
      const swing = casting ? 0 : Math.sin(boss.phase) * 0.4;
      const grs = s / 3.25;

      const wool = flash ? '#ffffff' : '#f8f9fa';
      const gold = '#ffd740';
      const bronze = '#c88a12';
      const part = (lx, ly, lz, sx, sy, sz, col, mat, pitch = 0, roll = 0, alpha = 1) => {
        const wx = boss.x + (rx * lx + fx * lz) * s;
        const wy = boss.y + ly * s;
        const wz = boss.z + (rz * lx + fz * lz) * s;
        e.box(wx, wy, wz, sx * s, sy * s, sz * s, col, mat, alpha, pitch, yaw, roll);
      };

      // 10 Orbiting Golden Bells & Goat Stars!
      for (let i = 0; i < 10; i++) {
        const a = this.time * 2.9 + (i / 10) * Math.PI * 2;
        e.box(
          boss.x + Math.cos(a) * 5.8 * grs,
          boss.y + (3.2 + Math.sin(this.time * 5 + i) * 1.6) * grs,
          boss.z + Math.sin(a) * 5.8 * grs,
          0.68 * grs, 0.78 * grs, 0.68 * grs, i % 2 === 0 ? gold : '#ffffff', MAT.NEON, 1, a, a, 0, false
        );
      }

      // Golden Hooved Legs & Fluffy White-Gold Armored Goat Torso
      part(-0.42, 0.62, 0, 0.66, 1.24, 0.70, bronze, MAT.METAL, swing);
      part( 0.42, 0.62, 0, 0.66, 1.24, 0.70, bronze, MAT.METAL, -swing);
      part(0, 1.88, 0, 1.78, 1.56, 1.08, wool, MAT.STUD);
      // Giant Golden Goat Neck Bell (Sino de Cabra!)
      part(0, 2.38, 0.56, 1.45, 0.24, 0.16, '#ff3838', MAT.NEON);
      part(0, 1.98, 0.74, 0.62, 0.72, 0.52, gold, MAT.METAL, Math.sin(this.time * 9) * 0.25);

      // 4 Glorious Golden Angel-GOAT Wings!
      const flap = Math.sin(this.time * 6.5) * 0.26;
      part(-1.95, 2.65, -0.60, 2.55, 0.85, 0.18, gold, MAT.NEON, 0.12, 0.44 + flap, 0.94);
      part( 1.95, 2.65, -0.60, 2.55, 0.85, 0.18, gold, MAT.NEON, 0.12, -0.44 - flap, 0.94);
      part(-1.75, 1.85, -0.64, 2.05, 0.65, 0.16, '#ffffff', MAT.NEON, 0.12, 0.16 - flap * 0.5, 0.9);
      part( 1.75, 1.85, -0.64, 2.05, 0.65, 0.16, '#ffffff', MAT.NEON, 0.12, -0.16 + flap * 0.5, 0.9);

      // Muscular Goat Arms + Golden Goat Hammer/Staff!
      const armL = casting ? -2.25 : -swing;
      const armR = casting ? -2.25 : swing;
      part(-1.32, 2.48, 0, 1.04, 0.56, 1.06, gold, MAT.METAL, 0, 0.25);
      part( 1.32, 2.48, 0, 1.04, 0.56, 1.06, gold, MAT.METAL, 0, -0.25);
      part(-1.20, 1.72, 0, 0.60, 1.24, 0.64, wool, MAT.STUD, armL);
      part( 1.20, 1.72, 0, 0.60, 1.24, 0.64, wool, MAT.STUD, armR);
      part(1.32, 1.75, 1.35, 0.20, 0.20, 2.8, gold, MAT.METAL, armR - 0.35);
      part(1.32, 2.25, 2.55, 1.25, 0.78, 0.78, gold, MAT.NEON, armR - 0.35);

      // ICONIC GIANT GOAT HEAD + SNOUT + GOATEE BEARD + CURVED GOLD RAM HORNS + CROWN!
      part(0, 3.12, 0, 1.08, 0.98, 1.12, wool, MAT.STUD);
      part(0, 2.98, 0.76, 0.74, 0.58, 0.72, '#ffffff', MAT.SMOOTH);       // Goat Snout
      part(0, 2.54, 0.76, 0.36, 0.52, 0.34, '#e2e8f0', MAT.SMOOTH);       // Epic Goat Goatee Beard!
      part(-0.36, 3.22, 0.56, 0.24, 0.24, 0.10, gold, MAT.NEON);          // Glowing Left Goat Eye
      part( 0.36, 3.22, 0.56, 0.24, 0.24, 0.10, gold, MAT.NEON);          // Glowing Right Goat Eye
      part(-0.76, 3.22, 0.08, 0.46, 0.22, 0.28, '#e2e8f0', MAT.SMOOTH, 0, 0.25); // Floppy Left Ear
      part( 0.76, 3.22, 0.08, 0.46, 0.22, 0.28, '#e2e8f0', MAT.SMOOTH, 0, -0.25); // Floppy Right Ear
      // Huge Curved Golden Ram Horns!
      part(-0.56, 3.92, -0.25, 0.30, 1.45, 0.34, gold, MAT.METAL, -0.55, 0.32);
      part( 0.56, 3.92, -0.25, 0.30, 1.45, 0.34, gold, MAT.METAL, -0.55, -0.32);
      part(0, 3.82, 0.06, 0.82, 0.42, 0.82, gold, MAT.NEON);              // GOAT King Crown!

      if (boss.shieldTimer > 0) {
        e.box(boss.x, 5.8, boss.z, 9.2, 13.0, 9.2, gold, MAT.GLASS, 0.32, 0, this.time * 2.0, 0, false);
      }
      if (casting && boss.casting.type === 'summon') {
        e.cyl(boss.x, 15, boss.z, 2.0, 30, gold, MAT.NEON, 0.4, 0, 0, 0, false);
      }
    }

    // --- ⚡ BOSS HIPER SUPREMO (OVERDRIVE TITAN: 6 Hyper Wings, Triple Energy Rings, Twin Hyper Rail-Blades & Rainbow Reactor!) ---
    _drawSecretHyperBoss(e, boss) {
      const s = boss.scale;
      const yaw = boss.yaw || Math.PI;
      const fx = Math.sin(yaw), fz = Math.cos(yaw);
      const rx = Math.cos(yaw), rz = -Math.sin(yaw);
      const flash = boss.hitFlash > 0;
      const casting = !!boss.casting;
      const swing = casting ? 0 : Math.sin(boss.phase) * 0.42;
      const hrs = s / 3.5;

      const dark = flash ? '#ffffff' : '#0c0520';
      const mag = '#ff00ff';
      const cyan = '#00f5ff';
      const gold = '#ffd740';
      const part = (lx, ly, lz, sx, sy, sz, col, mat, pitch = 0, roll = 0, alpha = 1) => {
        const wx = boss.x + (rx * lx + fx * lz) * s;
        const wy = boss.y + ly * s;
        const wz = boss.z + (rz * lx + fz * lz) * s;
        e.box(wx, wy, wz, sx * s, sy * s, sz * s, col, mat, alpha, pitch, yaw, roll);
      };

      // 16 Orbiting Overdrive Hyper-Shards!
      for (let i = 0; i < 16; i++) {
        const a = this.time * 3.8 + (i / 16) * Math.PI * 2;
        const rad = (5.8 + Math.sin(this.time * 4 + i) * 0.8) * hrs;
        const col = i % 3 === 0 ? mag : (i % 3 === 1 ? cyan : gold);
        e.box(
          boss.x + Math.cos(a) * rad,
          boss.y + (3.6 + Math.sin(this.time * 6 + i * 0.7) * 2.1) * hrs,
          boss.z + Math.sin(a) * rad,
          0.62 * hrs, 0.85 * hrs, 0.62 * hrs, col, i % 4 === 0 ? MAT.RAINBOW : MAT.NEON, 1, a, a, 0, false
        );
      }

      // Giant Spinning Overdrive Halo behind the Boss!
      const hx = boss.x - fx * 0.75 * s;
      const hy = boss.y + 2.35 * s;
      const hz = boss.z - fz * 0.75 * s;
      for (let i = 0; i < 12; i++) {
        const a = this.time * 4.5 + (i / 12) * Math.PI * 2;
        const cx = hx + Math.cos(a) * 3.8 * hrs * rx;
        const cy = hy + Math.sin(a) * 3.8 * hrs;
        const cz = hz + Math.cos(a) * 3.8 * hrs * rz;
        e.box(cx, cy, cz, 0.52 * hrs, 0.52 * hrs, 0.52 * hrs, i % 2 === 0 ? mag : cyan, MAT.NEON, 1, a, yaw, 0, false);
      }

      // Cyber Armored Legs + Neon Thruster Knees
      part(-0.46, 0.65, 0, 0.70, 1.30, 0.74, dark, MAT.METAL, swing);
      part( 0.46, 0.65, 0, 0.70, 1.30, 0.74, dark, MAT.METAL, -swing);
      part(-0.46, 0.72, 0.40, 0.36, 0.38, 0.14, cyan, MAT.NEON, swing);
      part( 0.46, 0.72, 0.40, 0.36, 0.38, 0.14, mag, MAT.NEON, -swing);

      // Colossal Overdrive Torso + Giant Spinning Rainbow Hyper-Reactor!
      part(0, 1.95, 0, 1.92, 1.65, 1.12, dark, MAT.METAL);
      part(0, 1.95, 0.56, 1.15, 1.15, 0.18, mag, MAT.NEON, 0, this.time * 2.5);
      part(0, 1.95, 0.68, 0.72, 0.72, 0.32, '#ffffff', MAT.RAINBOW, 0, -this.time * 5.0);

      // 6 Blazing Overdrive Hyper-Wings!
      const flap = Math.sin(this.time * 8.5) * 0.28;
      for (const [wy, wl, baseR, col, mat] of [
        [3.15, 3.25, 0.55, mag, MAT.NEON],
        [2.32, 2.85, 0.22, '#ffffff', MAT.RAINBOW],
        [1.52, 2.35, -0.10, cyan, MAT.NEON]
      ]) {
        part(-2.30, wy, -0.66, wl, 0.74, 0.18, col, mat, 0.12, baseR + flap, 0.95);
        part( 2.30, wy, -0.66, wl, 0.74, 0.18, col, mat, 0.12, -baseR - flap, 0.95);
      }

      // Massive Overdrive Shoulders + Twin Hyper Rail-Cannons!
      const armL = casting ? -2.35 : -swing;
      const armR = casting ? -2.35 : swing;
      part(-1.42, 2.62, 0, 1.16, 0.64, 1.18, mag, MAT.NEON, 0, 0.28);
      part( 1.42, 2.62, 0, 1.16, 0.64, 1.18, cyan, MAT.NEON, 0, -0.28);
      part(-1.28, 1.75, 0, 0.64, 1.30, 0.68, dark, MAT.METAL, armL);
      part( 1.28, 1.75, 0, 0.64, 1.30, 0.68, dark, MAT.METAL, armR);
      for (const side of [-1, 1]) {
        const sp = (side === 1 ? armR : armL) - 0.35;
        part(side * 1.42, 1.82, 1.45, 0.44, 0.44, 3.25, dark, MAT.METAL, sp);
        part(side * 1.42, 2.08, 2.05, 0.22, 0.22, 2.65, side === 1 ? cyan : mag, MAT.NEON, sp);
        part(side * 1.42, 1.82, 3.15, 0.68, 0.68, 0.68, '#ffffff', MAT.RAINBOW, this.time * 6);
      }

      // Cyber Overlord Helmet + Electric Gold Visor + Twin Hyper Lightning Horns + Floating Rainbow Crown!
      part(0, 3.18, 0, 1.06, 1.00, 1.04, dark, MAT.METAL);
      part(0, 3.20, 0.54, 0.88, 0.28, 0.12, gold, MAT.NEON);
      part(-0.56, 3.98, 0, 0.28, 1.35, 0.28, cyan, MAT.NEON, -0.22, 0.32);
      part( 0.56, 3.98, 0, 0.28, 1.35, 0.28, mag, MAT.NEON, -0.22, -0.32);
      part(0, 4.65 + Math.sin(this.time * 6) * 0.18, 0, 1.05, 0.52, 1.05, '#ffffff', MAT.RAINBOW, 0, 0.785);

      if (boss.shieldTimer > 0) {
        e.box(boss.x, 6.6, boss.z, 10.4, 14.4, 10.4, mag, MAT.GLASS, 0.32, 0, this.time * 2.8, 0, false);
        e.box(boss.x, 6.6, boss.z, 9.6, 13.6, 9.6, cyan, MAT.GLASS, 0.22, 0, -this.time * 2.4, 0, false);
      }
      if (casting && boss.casting.type === 'summon') {
        e.cyl(boss.x, 17, boss.z, 2.4, 34, mag, MAT.NEON, 0.42, 0, 0, 0, false);
      }
    }

    // --- 🛡️ BOSS ADM SUPREMO (SERVER OWNER OVERLORD: Giant Roblox BAN HAMMER, Admin Console, 6 Matrix Wings & Royal Crown!) ---
    _drawSecretAdmBoss(e, boss) {
      const s = boss.scale;
      const yaw = boss.yaw || Math.PI;
      const fx = Math.sin(yaw), fz = Math.cos(yaw);
      const rx = Math.cos(yaw), rz = -Math.sin(yaw);
      const flash = boss.hitFlash > 0;
      const casting = !!boss.casting;
      const swing = casting ? 0 : Math.sin(boss.phase) * 0.42;
      const ars = s / 3.7;

      const dark = flash ? '#ffffff' : '#06140c';
      const grn = '#00ff66';
      const gold = '#ffd740';
      const red = '#ff1744';
      const part = (lx, ly, lz, sx, sy, sz, col, mat, pitch = 0, roll = 0, alpha = 1) => {
        const wx = boss.x + (rx * lx + fx * lz) * s;
        const wy = boss.y + ly * s;
        const wz = boss.z + (rz * lx + fz * lz) * s;
        e.box(wx, wy, wz, sx * s, sy * s, sz * s, col, mat, alpha, pitch, yaw, roll);
      };

      // 18 Orbiting Matrix Admin Command Cubes!
      for (let i = 0; i < 18; i++) {
        const a = this.time * 4.0 + (i / 18) * Math.PI * 2;
        const rad = (6.2 + Math.sin(this.time * 4.5 + i) * 0.85) * ars;
        const col = i % 3 === 0 ? grn : (i % 3 === 1 ? gold : red);
        e.box(
          boss.x + Math.cos(a) * rad,
          boss.y + (3.8 + Math.sin(this.time * 6.5 + i * 0.65) * 2.3) * ars,
          boss.z + Math.sin(a) * rad,
          0.66 * ars, 0.66 * ars, 0.66 * ars, col, i % 5 === 0 ? MAT.RAINBOW : MAT.NEON, 1, a, a, 0, false
        );
      }

      // Giant Spinning Matrix Admin Halo behind the Boss!
      const hx = boss.x - fx * 0.78 * s;
      const hy = boss.y + 2.45 * s;
      const hz = boss.z - fz * 0.78 * s;
      for (let i = 0; i < 14; i++) {
        const a = this.time * 4.2 + (i / 14) * Math.PI * 2;
        const cx = hx + Math.cos(a) * 4.2 * ars * rx;
        const cy = hy + Math.sin(a) * 4.2 * ars;
        const cz = hz + Math.cos(a) * 4.2 * ars * rz;
        e.box(cx, cy, cz, 0.56 * ars, 0.56 * ars, 0.56 * ars, i % 2 === 0 ? grn : gold, MAT.NEON, 1, a, yaw, 0, false);
      }

      // Royal Matrix Armored Legs + Gold Trim
      part(-0.48, 0.65, 0, 0.72, 1.30, 0.76, dark, MAT.METAL, swing);
      part( 0.48, 0.65, 0, 0.72, 1.30, 0.76, dark, MAT.METAL, -swing);
      part(-0.48, 0.72, 0.42, 0.40, 0.36, 0.14, grn, MAT.NEON, swing);
      part( 0.48, 0.72, 0.42, 0.40, 0.36, 0.14, grn, MAT.NEON, -swing);

      // Colossal Admin Owner Torso + Royal Gold Shield Emblem + Matrix Core!
      part(0, 1.98, 0, 1.98, 1.68, 1.16, dark, MAT.METAL);
      part(0, 1.98, 0.60, 1.24, 1.18, 0.16, gold, MAT.METAL);
      part(0, 1.98, 0.72, 0.76, 0.76, 0.24, grn, MAT.NEON, 0, this.time * 3.5);

      // 6 Massive Admin Overlord Wings (Matrix Green, Rainbow, BAN Crimson)!
      const flap = Math.sin(this.time * 8.0) * 0.28;
      for (const [wy, wl, baseR, col, mat] of [
        [3.20, 3.45, 0.55, grn, MAT.NEON],
        [2.35, 2.95, 0.22, '#ffffff', MAT.RAINBOW],
        [1.55, 2.45, -0.10, red, MAT.NEON]
      ]) {
        part(-2.38, wy, -0.68, wl, 0.78, 0.18, col, mat, 0.12, baseR + flap, 0.95);
        part( 2.38, wy, -0.68, wl, 0.78, 0.18, col, mat, 0.12, -baseR - flap, 0.95);
      }

      // Royal Gold Pauldrons + Left Admin Command Tablet + Right COLOSSAL ROBLOX BAN HAMMER!
      const armL = casting ? -2.20 : -swing;
      const armR = casting ? -2.45 : swing;
      part(-1.46, 2.65, 0, 1.20, 0.66, 1.20, gold, MAT.METAL, 0, 0.28);
      part( 1.46, 2.65, 0, 1.20, 0.66, 1.20, gold, MAT.METAL, 0, -0.28);
      part(-1.32, 1.78, 0, 0.66, 1.32, 0.70, dark, MAT.METAL, armL);
      part( 1.32, 1.78, 0, 0.66, 1.32, 0.70, dark, MAT.METAL, armR);

      // Left Hand: Glowing Green Holographic Admin Command Console!
      part(-1.44, 1.95, 1.25, 1.10, 0.76, 0.16, grn, MAT.NEON, armL - 0.55);
      part(-1.44, 1.95, 1.34, 0.85, 0.52, 0.10, '#04180b', MAT.SMOOTH, armL - 0.55);

      // Right Hand: COLOSSAL ROBLOX BAN HAMMER!
      const hp = armR - 0.45;
      part(1.48, 1.78, 1.65, 0.28, 0.28, 3.85, gold, MAT.METAL, hp);             // Long Gold Ban Hammer Shaft
      part(1.48, 2.38, 3.25, 2.25, 1.15, 1.18, red, MAT.NEON, hp);               // Giant Crimson BAN Hammer Head!
      part(1.48, 2.38, 3.25, 2.45, 0.34, 1.28, gold, MAT.METAL, hp);             // Gold Hammer Bands
      part(1.48, 2.38, 3.25, 0.68, 1.26, 1.26, grn, MAT.NEON, hp);               // Glowing Matrix Stripe

      // Royal Dominus Admin Hood + Blazing Green Visor + Giant Floating Rainbow Owner Crown!
      part(0, 3.22, 0, 1.12, 1.04, 1.10, dark, MAT.METAL);
      part(0, 3.24, 0.58, 0.92, 0.32, 0.12, grn, MAT.NEON);
      part(0, 3.88, 0, 1.26, 0.46, 1.26, gold, MAT.METAL);
      part(0, 4.68 + Math.sin(this.time * 5.8) * 0.20, 0, 1.12, 0.56, 1.12, '#ffffff', MAT.RAINBOW, 0, 0.785);

      if (boss.shieldTimer > 0) {
        e.box(boss.x, 7.0, boss.z, 11.2, 15.2, 11.2, grn, MAT.GLASS, 0.34, 0, this.time * 2.8, 0, false);
        e.box(boss.x, 7.0, boss.z, 10.2, 14.2, 10.2, gold, MAT.GLASS, 0.24, 0, -this.time * 2.4, 0, false);
      }
      if (casting && boss.casting.type === 'summon') {
        e.cyl(boss.x, 18, boss.z, 2.6, 36, grn, MAT.NEON, 0.44, 0, 0, 0, false);
      }
    }

    // --- ⚽👑 BOSS CRISTIANO RONALDO (CR7 TITAN: Portugal Red/Green/Gold #7 Kit, 5 Orbiting Golden Ballons d'Or, Golden Cleats & Trophy!) ---
    _drawSecretCr7Boss(e, boss) {
      const s = boss.scale;
      const yaw = boss.yaw || Math.PI;
      const fx = Math.sin(yaw), fz = Math.cos(yaw);
      const rx = Math.cos(yaw), rz = -Math.sin(yaw);
      const flash = boss.hitFlash > 0;
      const casting = !!boss.casting;
      const swing = casting ? 0 : Math.sin(boss.phase) * 0.48;
      const crs = s / 3.6;

      const red = flash ? '#ffffff' : '#d50000';
      const grn = '#00a846';
      const gold = '#ffd740';
      const skin = '#f4c7a1';
      const hair = '#1a120e';
      const part = (lx, ly, lz, sx, sy, sz, col, mat, pitch = 0, roll = 0, alpha = 1) => {
        const wx = boss.x + (rx * lx + fx * lz) * s;
        const wy = boss.y + ly * s;
        const wz = boss.z + (rz * lx + fz * lz) * s;
        e.box(wx, wy, wz, sx * s, sy * s, sz * s, col, mat, alpha, pitch, yaw, roll);
      };

      // 5 GIANT SPINNING GOLDEN BALLONS D'OR / SOCCER BALLS ORBITING CR7!
      for (let i = 0; i < 5; i++) {
        const a = this.time * 3.4 + (i / 5) * Math.PI * 2;
        const bx = boss.x + Math.cos(a) * 6.0 * crs;
        const by = boss.y + (3.6 + Math.sin(this.time * 5.2 + i * 1.2) * 1.9) * crs;
        const bz = boss.z + Math.sin(a) * 6.0 * crs;
        e.box(bx, by, bz, 1.05 * crs, 1.05 * crs, 1.05 * crs, gold, MAT.NEON, 1, a * 2, a * 3, 0, false);
        e.box(bx, by, bz, 1.12 * crs, 0.36 * crs, 0.36 * crs, '#111111', MAT.SMOOTH, 1, a * 2, a * 3, 0, false);
      }

      // Athletic Football Legs (Green Shorts + Red Socks + Golden Cleats!)
      part(-0.44, 0.65, 0, 0.66, 1.28, 0.70, grn, MAT.SMOOTH, swing);
      part( 0.44, 0.65, 0, 0.66, 1.28, 0.70, grn, MAT.SMOOTH, -swing);
      part(-0.44, 0.16, 0.12, 0.70, 0.32, 0.92, gold, MAT.METAL, swing);  // Golden Boot Left
      part( 0.44, 0.16, 0.12, 0.70, 0.32, 0.92, gold, MAT.METAL, -swing); // Golden Boot Right

      // Iconic Portugal Crimson & Gold #7 Jersey Torso!
      part(0, 1.92, 0, 1.84, 1.62, 1.08, red, MAT.STUD);
      part(0, 1.56, 0.55, 1.72, 0.34, 0.10, grn, MAT.SMOOTH);             // Diagonal/Lower Green Band
      // Glowing Golden "#7" Crest on Front & Back!
      part(0, 2.18, 0.58, 0.76, 0.18, 0.10, gold, MAT.NEON);              // Top bar of 7
      part(0.18, 1.86, 0.58, 0.20, 0.70, 0.10, gold, MAT.NEON, 0, -0.32); // Diagonal stem of 7
      part(0, 2.18, -0.58, 0.86, 0.20, 0.10, gold, MAT.NEON);             // Back #7 top
      part(-0.18, 1.84, -0.58, 0.22, 0.76, 0.10, gold, MAT.NEON, 0, 0.32);

      // 4 Glorious Stadium Champion Wings (Ballon d'Or Gold & Portugal Red)!
      const flap = Math.sin(this.time * 7.5) * 0.26;
      part(-2.15, 2.75, -0.64, 2.85, 0.82, 0.18, gold, MAT.NEON, 0.12, 0.46 + flap, 0.94);
      part( 2.15, 2.75, -0.64, 2.85, 0.82, 0.18, gold, MAT.NEON, 0.12, -0.46 - flap, 0.94);
      part(-1.85, 1.92, -0.66, 2.25, 0.66, 0.16, red, MAT.NEON, 0.12, 0.14 - flap * 0.5, 0.92);
      part( 1.85, 1.92, -0.66, 2.25, 0.66, 0.16, red, MAT.NEON, 0.12, -0.14 + flap * 0.5, 0.92);

      // Iconic SIIIUUU Celebration Arms (Spread wide when casting!) + Golden Trophy & Soccer Ball!
      const armL = casting ? -2.35 : -swing;
      const armR = casting ? -2.35 : swing;
      const armRoll = casting ? 0.68 : 0.12;
      part(-1.32, 2.48, 0, 0.92, 0.52, 0.96, red, MAT.STUD, 0, armRoll);
      part( 1.32, 2.48, 0, 0.92, 0.52, 0.96, red, MAT.STUD, 0, -armRoll);
      part(-1.24, 1.72, 0, 0.58, 1.24, 0.62, skin, MAT.SMOOTH, armL, armRoll);
      part( 1.24, 1.72, 0, 0.58, 1.24, 0.62, skin, MAT.SMOOTH, armR, -armRoll);
      // Giant Golden Trophy in Right Hand!
      part(1.42, 1.92, 1.15, 0.34, 1.15, 0.34, gold, MAT.METAL, armR - 0.25);
      part(1.42, 2.65, 1.15, 0.98, 0.78, 0.98, gold, MAT.NEON, armR - 0.25);

      // Iconic CR7 Head + Spiky Dark Hair + Determined Glowing Gold Eyes + Champion Crown!
      part(0, 3.12, 0, 1.04, 1.00, 1.02, skin, MAT.SMOOTH);
      part(0, 3.68, -0.02, 1.08, 0.34, 1.06, hair, MAT.SMOOTH);           // Spiky CR7 Hair
      part(0, 3.84, 0.24, 0.84, 0.26, 0.42, hair, MAT.SMOOTH, -0.25);     // Front Hair Spike
      part(-0.26, 3.16, 0.53, 0.20, 0.20, 0.08, gold, MAT.NEON);          // Glowing Eye Left
      part( 0.26, 3.16, 0.53, 0.20, 0.20, 0.08, gold, MAT.NEON);          // Glowing Eye Right
      part(0, 4.32 + Math.sin(this.time * 5.5) * 0.16, 0, 0.98, 0.46, 0.98, gold, MAT.NEON, 0, 0.785); // Golden GOAT Crown!

      if (boss.shieldTimer > 0) {
        e.box(boss.x, 6.8, boss.z, 10.6, 14.6, 10.6, gold, MAT.GLASS, 0.34, 0, this.time * 2.6, 0, false);
        e.box(boss.x, 6.8, boss.z, 9.6, 13.6, 9.6, red, MAT.GLASS, 0.22, 0, -this.time * 2.2, 0, false);
      }
      if (casting && boss.casting.type === 'summon') {
        e.cyl(boss.x, 17, boss.z, 2.4, 34, gold, MAT.NEON, 0.42, 0, 0, 0, false);
      }
    }

    // --- ⚽👑 6 NEW FOOTBALL LEGEND BOSSES (David Beckham [photo style!], Messi, Neymar, Rei Pelé, Ronaldinho & Mbappé!) ---
    _drawLegendBoss(e, boss, kind) {
      const s = boss.scale;
      const yaw = boss.yaw || Math.PI;
      const fx = Math.sin(yaw), fz = Math.cos(yaw);
      const rx = Math.cos(yaw), rz = -Math.sin(yaw);
      const flash = boss.hitFlash > 0;
      const casting = !!boss.casting;
      const swing = casting ? 0 : Math.sin(boss.phase) * 0.48;
      const ls = s / 3.6;

      const styles = {
        boss_beckham:    { torso: '#b0bec5', inner: '#0f1e36', pants: '#1f3a60', arm: '#b0bec5', skin: '#ecc19c', hair: '#4a3525', wing1: '#90caf9', wing2: '#ffd740', eye: '#ffd740', balls: 6, jacket: true, tattoos: true, beard: true },
        boss_messi:      { torso: '#4fc3f7', stripe: '#ffffff', pants: '#111827', arm: '#4fc3f7', skin: '#f1c29b', hair: '#2c1e16', wing1: '#4fc3f7', wing2: '#ffd740', eye: '#ffd740', balls: 8, beard: true },
        boss_neymar:     { torso: '#ffea00', stripe: '#00c853', pants: '#1565c0', arm: '#ffea00', skin: '#d7a278', hair: '#ffd740', wing1: '#ffea00', wing2: '#00e676', eye: '#00e676', balls: 6, mohawk: true },
        boss_pele:       { torso: '#ffd740', stripe: '#00c853', pants: '#1565c0', arm: '#ffd740', skin: '#6b4226', hair: '#151210', wing1: '#ffd740', wing2: '#00e676', eye: '#ffd740', balls: 8, kingCrown: true },
        boss_ronaldinho: { torso: '#7c4dff', stripe: '#ffd740', pants: '#1a237e', arm: '#7c4dff', skin: '#9c6644', hair: '#151010', wing1: '#b388ff', wing2: '#ff4df0', eye: '#ffd740', balls: 7, longHair: true, headband: true },
        boss_mbappe:     { torso: '#1565c0', stripe: '#ff1744', pants: '#0d47a1', arm: '#1565c0', skin: '#6e472c', hair: '#121010', wing1: '#00e5ff', wing2: '#ff1744', eye: '#00e5ff', balls: 7, speedRings: true }
      };
      const st = styles[kind] || styles.boss_beckham;
      const torsoCol = flash ? '#ffffff' : st.torso;

      const part = (lx, ly, lz, sx, sy, sz, col, mat, pitch = 0, roll = 0, alpha = 1) => {
        const wx = boss.x + (rx * lx + fx * lz) * s;
        const wy = boss.y + ly * s;
        const wz = boss.z + (rz * lx + fz * lz) * s;
        e.box(wx, wy, wz, sx * s, sy * s, sz * s, col, mat, alpha, pitch, yaw, roll);
      };

      // Orbiting Golden Soccer Balls / Trophies!
      for (let i = 0; i < st.balls; i++) {
        const a = this.time * 3.5 + (i / st.balls) * Math.PI * 2;
        const bx = boss.x + Math.cos(a) * 6.0 * ls;
        const by = boss.y + (3.6 + Math.sin(this.time * 5.2 + i * 1.1) * 1.9) * ls;
        const bz = boss.z + Math.sin(a) * 6.0 * ls;
        e.box(bx, by, bz, 0.96 * ls, 0.96 * ls, 0.96 * ls, i % 2 === 0 ? '#ffd740' : st.wing1, MAT.NEON, 1, a * 2, a * 3, 0, false);
        e.box(bx, by, bz, 1.02 * ls, 0.34 * ls, 0.34 * ls, '#111111', MAT.SMOOTH, 1, a * 2, a * 3, 0, false);
      }

      // Legs + Golden Cleats / Boots
      part(-0.44, 0.65, 0, 0.66, 1.28, 0.70, st.pants, MAT.SMOOTH, swing);
      part( 0.44, 0.65, 0, 0.66, 1.28, 0.70, st.pants, MAT.SMOOTH, -swing);
      part(-0.44, 0.16, 0.12, 0.70, 0.32, 0.92, '#ffd740', MAT.METAL, swing);
      part( 0.44, 0.16, 0.12, 0.70, 0.32, 0.92, '#ffd740', MAT.METAL, -swing);

      // Torso (Beckham's open grey bomber jacket over navy tee, OR iconic striped football kit!)
      part(0, 1.92, 0, 1.84, 1.62, 1.08, torsoCol, st.jacket ? MAT.SMOOTH : MAT.STUD);
      if (st.jacket) {
        part(0, 1.90, 0.54, 0.78, 1.56, 0.12, st.inner, MAT.SMOOTH);
        part(-0.62, 1.92, 0.56, 0.52, 1.60, 0.12, '#cfd8dc', MAT.SMOOTH);
        part( 0.62, 1.92, 0.56, 0.52, 1.60, 0.12, '#cfd8dc', MAT.SMOOTH);
      } else if (st.stripe) {
        part(-0.42, 1.92, 0.55, 0.36, 1.58, 0.10, st.stripe, MAT.SMOOTH);
        part( 0.42, 1.92, 0.55, 0.36, 1.58, 0.10, st.stripe, MAT.SMOOTH);
      }

      // 4 Epic Legend Wings (6 for Rei Pelé!)
      const flap = Math.sin(this.time * 7.8) * 0.26;
      part(-2.15, 2.75, -0.64, 2.85, 0.82, 0.18, st.wing1, MAT.NEON, 0.12, 0.46 + flap, 0.94);
      part( 2.15, 2.75, -0.64, 2.85, 0.82, 0.18, st.wing1, MAT.NEON, 0.12, -0.46 - flap, 0.94);
      part(-1.85, 1.92, -0.66, 2.25, 0.66, 0.16, st.wing2, st.kingCrown ? MAT.RAINBOW : MAT.NEON, 0.12, 0.14 - flap * 0.5, 0.92);
      part( 1.85, 1.92, -0.66, 2.25, 0.66, 0.16, st.wing2, st.kingCrown ? MAT.RAINBOW : MAT.NEON, 0.12, -0.14 + flap * 0.5, 0.92);
      if (st.kingCrown) {
        part(-1.55, 1.25, -0.68, 1.85, 0.56, 0.16, '#ffd740', MAT.NEON, 0.12, -0.14 + flap * 0.4, 0.92);
        part( 1.55, 1.25, -0.68, 1.85, 0.56, 0.16, '#ffd740', MAT.NEON, 0.12, 0.14 - flap * 0.4, 0.92);
      }

      // Arms (with Beckham's rolled grey bomber sleeves + tattooed dark forearms!) + Golden Trophy!
      const armL = casting ? -2.25 : -swing;
      const armR = casting ? -2.25 : swing;
      part(-1.32, 2.48, 0, 0.92, 0.52, 0.96, st.arm, MAT.SMOOTH, 0, 0.15);
      part( 1.32, 2.48, 0, 0.92, 0.52, 0.96, st.arm, MAT.SMOOTH, 0, -0.15);
      part(-1.24, 1.72, 0, 0.58, 1.24, 0.62, st.tattoos ? '#37474f' : st.skin, MAT.SMOOTH, armL);
      part( 1.24, 1.72, 0, 0.58, 1.24, 0.62, st.tattoos ? '#37474f' : st.skin, MAT.SMOOTH, armR);
      part(1.42, 1.92, 1.15, 0.34, 1.15, 0.34, '#ffd740', MAT.METAL, armR - 0.25);
      part(1.42, 2.65, 1.15, 0.98, 0.78, 0.98, '#ffd740', MAT.NEON, armR - 0.25);

      // Head + Distinctive Hair / Beard / Headband + Crown!
      part(0, 3.12, 0, 1.04, 1.00, 1.02, st.skin, MAT.SMOOTH);
      part(0, 3.68, -0.02, 1.08, 0.34, 1.06, st.hair, MAT.SMOOTH);
      if (st.mohawk) part(0, 3.95, 0.08, 0.38, 0.44, 0.96, '#ffd740', MAT.NEON);
      if (st.longHair) part(0, 3.05, -0.58, 1.16, 1.32, 0.32, st.hair, MAT.SMOOTH);
      if (st.headband) part(0, 3.48, 0.06, 1.12, 0.18, 1.10, '#ffffff', MAT.NEON);
      if (st.beard) part(0, 2.74, 0.44, 0.88, 0.36, 0.24, st.hair, MAT.SMOOTH);
      part(-0.26, 3.18, 0.53, 0.20, 0.20, 0.08, st.eye, MAT.NEON);
      part( 0.26, 3.18, 0.53, 0.20, 0.20, 0.08, st.eye, MAT.NEON);
      part(0, 4.35 + Math.sin(this.time * 5.5) * 0.16, 0, 1.02, 0.48, 1.02, st.kingCrown ? '#ffffff' : '#ffd740', st.kingCrown ? MAT.RAINBOW : MAT.NEON, 0, 0.785);

      if (st.speedRings) {
        e.cyl(boss.x, boss.y + 4.5 * ls, boss.z, 5.2 * ls, 0.18 * ls, '#00e5ff', MAT.NEON, 0.8, 0.35, this.time * 5, 0, false);
      }
      if (boss.shieldTimer > 0) {
        e.box(boss.x, 6.8, boss.z, 10.6, 14.6, 10.6, st.wing1, MAT.GLASS, 0.34, 0, this.time * 2.6, 0, false);
      }
      if (casting && boss.casting.type === 'summon') {
        e.cyl(boss.x, 17, boss.z, 2.4, 34, st.wing1, MAT.NEON, 0.42, 0, 0, 0, false);
      }
    }

    // --- NEW BOSS #2: Colossal 3D Imperador Vulcânico (Magma Dragon Titan!) ---
    _drawVolcanoBoss(e, boss) {
      const s = boss.scale;
      const yaw = boss.yaw || Math.PI;
      const fx = Math.sin(yaw), fz = Math.cos(yaw);
      const rx = Math.cos(yaw), rz = -Math.sin(yaw);
      const flash = boss.hitFlash > 0;
      const casting = !!boss.casting;
      const swing = casting ? 0 : Math.sin(boss.phase) * 0.42;

      const obsidian = flash ? '#ffffff' : '#1e1416';
      const magma = '#ff5722';
      const lava = '#ffab00';
      const brightFire = '#fff176';

      const part = (lx, ly, lz, sx, sy, sz, col, mat, pitch = 0, roll = 0, alpha = 1) => {
        const wx = boss.x + (rx * lx + fx * lz) * s;
        const wy = boss.y + ly * s;
        const wz = boss.z + (rz * lx + fz * lz) * s;
        e.box(wx, wy, wz, sx * s, sy * s, sz * s, col, mat, alpha, pitch, yaw, roll);
      };

      // 6 Orbiting Blazing Fireballs!
      for (let i = 0; i < 6; i++) {
        const a = this.time * 2.4 + (i / 6) * Math.PI * 2;
        e.box(boss.x + Math.cos(a) * 3.8, 2.2 + Math.sin(this.time * 5 + i) * 0.6, boss.z + Math.sin(a) * 3.8, 0.75, 0.75, 0.75, lava, MAT.NEON, 1, this.time * 5, a, 0, false);
      }

      // Obsidian Magma-Cracked Legs & Chest Furnace Core
      part(-0.38, 0.62, 0, 0.66, 1.24, 0.68, obsidian, MAT.STUD, swing);
      part( 0.38, 0.62, 0, 0.66, 1.24, 0.68, obsidian, MAT.STUD, -swing);
      part(-0.38, 0.65, 0.36, 0.28, 0.45, 0.1, magma, MAT.NEON, swing);
      part( 0.38, 0.65, 0.36, 0.28, 0.45, 0.1, magma, MAT.NEON, -swing);

      part(0, 1.84, 0, 1.66, 1.44, 0.96, obsidian, MAT.STUD);
      part(0, 1.90, 0.50, 0.92, 0.85, 0.16, magma, MAT.NEON);
      part(0, 1.90, 0.55, 0.52, 0.48, 0.14, brightFire, MAT.NEON);

      // Massive Blazing Magma Dragon Wings!
      const flap = Math.sin(this.time * 5.2) * 0.22;
      part(-1.75, 2.45, -0.58, 2.2, 1.25, 0.22, magma, MAT.NEON, 0.15, 0.36 + flap, 0.9);
      part( 1.75, 2.45, -0.58, 2.2, 1.25, 0.22, magma, MAT.NEON, 0.15, -0.36 - flap, 0.9);
      part(-2.25, 3.05, -0.68, 1.3, 0.62, 0.18, lava, MAT.NEON, 0.15, 0.52 + flap, 0.88);
      part( 2.25, 3.05, -0.68, 1.3, 0.62, 0.18, lava, MAT.NEON, 0.15, -0.52 - flap, 0.88);

      // Spiked Volcanic Shoulder Armor & Dual Flaming Fire-Fists!
      part(-1.26, 2.42, 0, 0.98, 0.56, 1.04, obsidian, MAT.METAL, 0, 0.28);
      part( 1.26, 2.42, 0, 0.98, 0.56, 1.04, obsidian, MAT.METAL, 0, -0.28);
      part(-1.32, 2.74, 0, 0.42, 0.72, 0.42, lava, MAT.NEON, 0, 0.35);
      part( 1.32, 2.74, 0, 0.42, 0.72, 0.42, lava, MAT.NEON, 0, -0.35);

      const armL = casting ? -2.2 : -swing;
      const armR = casting ? -2.2 : swing;
      part(-1.14, 1.68, 0, 0.58, 1.22, 0.62, obsidian, MAT.STUD, armL);
      part( 1.14, 1.68, 0, 0.58, 1.22, 0.62, obsidian, MAT.STUD, armR);
      part(-1.14, 1.12, 0.15, 0.76, 0.62, 0.76, lava, MAT.NEON, armL); // Left molten fist
      part( 1.14, 1.12, 0.15, 0.76, 0.62, 0.76, lava, MAT.NEON, armR); // Right molten fist

      // Volcanic Crowned Helmet + Fiery Eyes + Jagged Fire Horns
      part(0, 3.00, 0, 0.94, 0.88, 0.92, obsidian, MAT.METAL);
      part(-0.22, 3.02, 0.48, 0.26, 0.16, 0.08, brightFire, MAT.NEON);
      part( 0.22, 3.02, 0.48, 0.26, 0.16, 0.08, brightFire, MAT.NEON);
      part(-0.58, 3.72, 0, 0.26, 1.18, 0.28, magma, MAT.NEON, -0.15, 0.32);
      part( 0.58, 3.72, 0, 0.26, 1.18, 0.28, magma, MAT.NEON, -0.15, -0.32);
      part(0, 3.66, 0, 0.32, 0.82, 0.32, lava, MAT.NEON);

      if (boss.shieldTimer > 0) {
        e.box(boss.x, 4.4, boss.z, 6.8, 9.2, 6.8, '#ff6d00', MAT.GLASS, 0.34, 0, this.time * 1.6, 0, false);
      }
      if (casting && boss.casting.type === 'summon') {
        e.cyl(boss.x, 12, boss.z, 1.5, 24, '#ff6d00', MAT.NEON, 0.36, 0, 0, 0, false);
      }
    }

    // --- NEW BOSS #3: Colossal 3D Titã Glacial Supremo (Cyber Ice Colossus!) ---
    _drawGlacialBoss(e, boss) {
      const s = boss.scale;
      const yaw = boss.yaw || Math.PI;
      const fx = Math.sin(yaw), fz = Math.cos(yaw);
      const rx = Math.cos(yaw), rz = -Math.sin(yaw);
      const flash = boss.hitFlash > 0;
      const casting = !!boss.casting;
      const swing = casting ? 0 : Math.sin(boss.phase) * 0.38;

      const frostWhite = flash ? '#ffffff' : '#dceeff';
      const glacierBlue = flash ? '#ffffff' : '#0288d1';
      const iceNeon = '#40f0ff';
      const crystalCore = '#ffffff';

      const part = (lx, ly, lz, sx, sy, sz, col, mat, pitch = 0, roll = 0, alpha = 1) => {
        const wx = boss.x + (rx * lx + fx * lz) * s;
        const wy = boss.y + ly * s;
        const wz = boss.z + (rz * lx + fz * lz) * s;
        e.box(wx, wy, wz, sx * s, sy * s, sz * s, col, mat, alpha, pitch, yaw, roll);
      };

      // Swirling Blizzard Ice Shards orbiting Titan!
      for (let i = 0; i < 8; i++) {
        const a = -this.time * 2.1 + (i / 8) * Math.PI * 2;
        e.box(boss.x + Math.cos(a) * 4.1, 1.8 + (i % 3) * 1.6, boss.z + Math.sin(a) * 4.1, 0.36, 1.25, 0.36, iceNeon, MAT.NEON, 0.85, 0.3, a, 0.3, false);
      }

      // Armored Glacier Legs & Crystal Torso
      part(-0.38, 0.62, 0, 0.64, 1.24, 0.68, glacierBlue, MAT.METAL, swing);
      part( 0.38, 0.62, 0, 0.64, 1.24, 0.68, glacierBlue, MAT.METAL, -swing);
      part(0, 1.84, 0, 1.62, 1.44, 0.96, frostWhite, MAT.METAL);
      part(0, 1.88, 0.50, 0.78, 0.78, 0.18, iceNeon, MAT.NEON, 0, 0.785);
      part(0, 1.88, 0.56, 0.42, 0.42, 0.14, crystalCore, MAT.NEON, 0, 0.785);

      // Giant Frozen Crystal Back Spikes!
      for (const [bx, by, br] of [[-0.95, 2.75, 0.38], [0, 3.05, 0], [0.95, 2.75, -0.38]]) {
        part(bx, by, -0.68, 0.42, 1.85, 0.42, iceNeon, MAT.GLASS, -0.35, br, 0.82);
      }

      // Crystalline Shoulder Armor & Arms + Colossal Frost Battleaxe!
      part(-1.24, 2.42, 0, 0.96, 0.54, 1.02, glacierBlue, MAT.METAL, 0, 0.25);
      part( 1.24, 2.42, 0, 0.96, 0.54, 1.02, glacierBlue, MAT.METAL, 0, -0.25);
      const armL = casting ? -2.1 : -swing;
      const armR = casting ? -2.35 : swing;
      part(-1.12, 1.68, 0, 0.56, 1.22, 0.60, frostWhite, MAT.METAL, armL);
      part( 1.12, 1.68, 0, 0.56, 1.22, 0.60, frostWhite, MAT.METAL, armR);

      // Colossal Frost Halberd / Double-Headed Ice Axe in Right Hand!
      const axeP = armR - 0.3;
      part(1.24, 1.58, 0.72, 0.16, 0.16, 2.8, glacierBlue, MAT.METAL, axeP);
      part(1.24, 2.02, 2.12, 1.35, 0.85, 0.26, iceNeon, MAT.NEON, axeP);
      part(1.24, 2.02, 2.15, 0.85, 0.42, 0.32, crystalCore, MAT.METAL, axeP);

      // Royal Ice Crown Helmet + Floating Frost Halo
      part(0, 3.00, 0, 0.92, 0.88, 0.92, frostWhite, MAT.METAL);
      part(0, 3.02, 0.48, 0.74, 0.24, 0.09, iceNeon, MAT.NEON);
      part(0, 3.60, 0, 0.98, 0.42, 0.98, glacierBlue, MAT.METAL);
      part(-0.45, 3.92, 0, 0.22, 0.65, 0.22, iceNeon, MAT.NEON);
      part( 0.45, 3.92, 0, 0.22, 0.65, 0.22, iceNeon, MAT.NEON);
      part(0, 4.02, 0, 0.28, 0.82, 0.28, crystalCore, MAT.NEON);
      e.cyl(boss.x, 10.6 + Math.sin(this.time * 4) * 0.25, boss.z, 2.1, 0.18, iceNeon, MAT.NEON);

      if (boss.shieldTimer > 0) {
        e.box(boss.x, 4.6, boss.z, 7.0, 9.6, 7.0, '#40f0ff', MAT.GLASS, 0.36, 0, -this.time * 1.4, 0, false);
      }
      if (casting && boss.casting.type === 'summon') {
        e.cyl(boss.x, 12, boss.z, 1.5, 24, '#40f0ff', MAT.NEON, 0.36, 0, 0, 0, false);
      }
    }

    // --- Colossal 3D Final Boss (Spectral Shadow Overlord matching uploaded image!) ---
    _drawFinalBoss(e, boss) {
      const s = boss.scale;
      const yaw = boss.yaw || Math.PI;
      const fx = Math.sin(yaw), fz = Math.cos(yaw);
      const rx = Math.cos(yaw), rz = -Math.sin(yaw);
      const flash = boss.hitFlash > 0;
      const casting = !!boss.casting;
      const swing = casting ? 0 : Math.sin(boss.phase) * 0.4;

      const darkIron = flash ? '#ffffff' : '#313644';
      const steel = flash ? '#ffffff' : '#858e9e';
      const shadowPurple = flash ? '#ffffff' : '#3c2557';
      const scarfCol = flash ? '#ffffff' : '#52386e';
      const specGlow = '#d39bff';
      const specBright = '#f2dcff';

      const part = (lx, ly, lz, sx, sy, sz, col, mat, pitch = 0, roll = 0, alpha = 1) => {
        const wx = boss.x + (rx * lx + fx * lz) * s;
        const wy = boss.y + ly * s;
        const wz = boss.z + (rz * lx + fz * lz) * s;
        e.box(wx, wy, wz, sx * s, sy * s, sz * s, col, mat, alpha, pitch, yaw, roll);
      };

      // Rotating Violet Spectral Ground Aura Ring (scales cleanly for both Boss & Player Boss Skin!)
      const auraR = 3.1 * (s / 2.25);
      const auraW = 1.1 * (s / 2.25);
      for (let i = 0; i < 8; i++) {
        const a = this.time * 1.8 + (i / 8) * Math.PI * 2;
        e.box(
          boss.x + Math.cos(a) * auraR, boss.y + 0.18, boss.z + Math.sin(a) * auraR,
          auraW, 0.12, 0.38 * (s / 2.25), specGlow, MAT.NEON, 0.85, 0, -a, 0, false
        );
      }

      // Armored Iron Legs + Spectral Knee Runes
      part(-0.36, 0.62, 0, 0.62, 1.24, 0.66, darkIron, MAT.METAL, swing);
      part( 0.36, 0.62, 0, 0.62, 1.24, 0.66, darkIron, MAT.METAL, -swing);
      part(-0.36, 0.65, 0.35, 0.32, 0.32, 0.1, specGlow, MAT.NEON, swing);
      part( 0.36, 0.65, 0.35, 0.32, 0.32, 0.1, specGlow, MAT.NEON, -swing);

      // Massive Dark Steel Torso + Draped Dark Purple Neck Scarf + Cape
      part(0, 1.82, 0, 1.56, 1.38, 0.92, darkIron, MAT.METAL);
      part(0, 2.48, 0.04, 1.48, 0.34, 0.98, scarfCol, MAT.SMOOTH);       // Iconic draped purple scarf!
      part(0, 1.38, -0.56, 1.55, 1.95, 0.16, shadowPurple, MAT.SMOOTH, 0.16); // Shadow mantle cape

      // SIGNATURE GLOWING LAVENDER-VIOLET V-SHAPED CRYSTAL CHEST COLLAR + IRON DIAMOND GEM!
      part(-0.52, 2.08, 0.49, 0.92, 0.24, 0.16, specGlow, MAT.NEON, 0, -0.55);
      part( 0.52, 2.08, 0.49, 0.92, 0.24, 0.16, specGlow, MAT.NEON, 0,  0.55);
      part( 0.0,  1.66, 0.50, 0.46, 0.46, 0.18, specGlow, MAT.NEON, 0,  0.785); // Glowing V-tip base
      part( 0.0,  1.96, 0.54, 0.42, 0.42, 0.20, steel,    MAT.METAL, 0, 0.785); // Sharp central steel diamond gem!

      // Colossal Flaring Spectral Crystal Shoulder Pauldrons!
      part(-1.18, 2.38, 0.04, 0.95, 0.48, 1.02, darkIron, MAT.METAL, 0, 0.32);
      part(-1.32, 2.58, 0.14, 1.15, 0.26, 0.92, specGlow, MAT.NEON, 0, 0.42);
      part( 1.18, 2.38, 0.04, 0.95, 0.48, 1.02, darkIron, MAT.METAL, 0, -0.32);
      part( 1.32, 2.58, 0.14, 1.15, 0.26, 0.92, specGlow, MAT.NEON, 0, -0.42);

      // Arms (Raise dramatically overhead when casting abilities!)
      let leftArmP = -swing;
      let rightArmP = swing;
      if (casting) {
        if (boss.casting.type === 'slam') {
          rightArmP = -2.35; // Raise Nightfall Mace HIGH!
          leftArmP = -1.2;
        } else if (boss.casting.type === 'meteors' || boss.casting.type === 'summon') {
          leftArmP = -2.25;
          rightArmP = -2.25;
        } else if (boss.casting.type === 'shield') {
          leftArmP = -1.1;
          rightArmP = -1.1;
        }
      }
      part(-1.08, 1.72, 0, 0.54, 1.18, 0.58, darkIron, MAT.METAL, leftArmP);
      part( 1.08, 1.72, 0, 0.54, 1.18, 0.58, darkIron, MAT.METAL, rightArmP);

      // Giant Spectral War-Mace ("Nightfall") in Right Gauntlet!
      const maceP = rightArmP - 0.3;
      part(1.20, 1.55, 0.72, 0.16, 0.16, 2.6, darkIron, MAT.METAL, maceP);
      part(1.20, 1.98, 2.05, 0.68, 0.68, 0.95, steel, MAT.METAL, maceP);
      part(1.20, 1.98, 2.15, 0.86, 0.32, 0.62, specGlow, MAT.NEON, maceP);
      part(1.20, 1.98, 2.15, 0.32, 0.86, 0.62, specGlow, MAT.NEON, maceP);

      // ICONIC SILVER HELMET MASK + GLOWING VIOLET EYES + TWIN SPECTRAL WING-HORNS!
      part(0, 2.98, 0, 0.88, 0.86, 0.88, steel, MAT.METAL);
      part(0, 2.94, 0.45, 0.66, 0.34, 0.1, '#15101f', MAT.SMOOTH);       // Dark recessed eye mask
      part(0, 2.96, 0.47, 0.14, 0.54, 0.12, steel, MAT.METAL);           // Sharp silver nose-guard bridge
      part(-0.20, 3.00, 0.49, 0.24, 0.13, 0.08, specBright, MAT.NEON, 0, -0.18); // Left piercing violet eye
      part( 0.20, 3.00, 0.49, 0.24, 0.13, 0.08, specBright, MAT.NEON, 0,  0.18); // Right piercing violet eye

      // Twin Curved Steel Inner Horns sweeping upward!
      part(-0.56, 3.72, -0.05, 0.24, 1.25, 0.28, steel, MAT.METAL, -0.12, 0.20);
      part( 0.56, 3.72, -0.05, 0.24, 1.25, 0.28, steel, MAT.METAL, -0.12, -0.20);

      // Twin Towering Blazing Ethereal Violet-White Flame Wings behind horns!
      const flamePulse = 0.12 * Math.sin(this.time * 9);
      part(-0.82, 4.15 + flamePulse, -0.18, 0.46, 1.75 + flamePulse * 2, 0.18, specGlow, MAT.NEON, -0.15, 0.28, 0.88);
      part( 0.82, 4.15 - flamePulse, -0.18, 0.46, 1.75 - flamePulse * 2, 0.18, specGlow, MAT.NEON, -0.15, -0.28, 0.88);
      part(-0.74, 4.35 + flamePulse, -0.14, 0.24, 1.25, 0.14, specBright, MAT.NEON, -0.15, 0.24, 0.92);
      part( 0.74, 4.35 - flamePulse, -0.14, 0.24, 1.25, 0.14, specBright, MAT.NEON, -0.15, -0.24, 0.92);

      // Active Spectral Crystal Shield Dome when Shield Ability is active!
      if (boss.shieldTimer > 0) {
        e.box(boss.x, 4.2, boss.z, 6.2, 8.6, 6.2, '#d39bff', MAT.GLASS, 0.32, 0, this.time * 1.4, 0, false);
        e.cyl(boss.x, 4.2, boss.z, 3.6, 0.3, '#f0d6ff', MAT.NEON, 0.85, 0.35, this.time * 3, 0, false);
      }

      // Dramatic Purple Sky Pillar while casting Summon!
      if (casting && boss.casting.type === 'summon') {
        e.cyl(boss.x, 12, boss.z, 1.4, 24, '#c77dff', MAT.NEON, 0.35, 0, 0, 0, false);
      }
    }

    // --- Render 3D Boss Ability Hazards (Colored Shockwave Rings & Meteors / Fireballs / Ice Shards!) ---
    _drawBossHazards(e) {
      // 1. Expanding Neon Shockwave Rings (Purple / Lava / Ice)
      for (const sw of this.shockwaves) {
        const segs = 20;
        const alpha = Math.max(0.15, 1 - sw.radius / sw.maxRadius);
        const segLen = (2 * Math.PI * sw.radius) / segs * 0.92;
        const col = sw.color || '#d39bff';
        for (let i = 0; i < segs; i++) {
          const a = (i / segs) * Math.PI * 2;
          const rx = sw.x + Math.cos(a) * sw.radius;
          const rz = sw.z + Math.sin(a) * sw.radius;
          e.box(rx, sw.y, rz, 0.55, 0.68, segLen, col, MAT.NEON, alpha, 0, -a, 0, false);
        }
      }

      // 2. Falling Meteors / Fireballs / Ice Stalactites + Pulsing Ground Warning Circles
      for (const m of this.meteors) {
        const warnPulse = 1 + 0.12 * Math.sin(this.time * 18);
        const col = m.color || '#c77dff';
        e.cyl(m.x, 0.18, m.z, 2.3 * warnPulse, 0.12, col, MAT.NEON, 0.58, 0, 0, 0, false);
        e.cyl(m.x, 0.22, m.z, 1.3 * warnPulse, 0.14, '#ffffff', MAT.NEON, 0.65, 0, 0, 0, false);
        if (m.delay <= 0.18) {
          if (m.isIce) {
            e.cone(m.x, m.y, m.z, 1.15, 3.6, col, MAT.NEON, 0.95, Math.PI, 0, 0);
          } else {
            e.box(m.x, m.y, m.z, 1.9, 1.9, 1.9, col, MAT.NEON, 1, this.time * 7, this.time * 5, 0);
            e.box(m.x, m.y + 1.5, m.z, 1.1, 2.8, 1.1, '#fff5d6', MAT.NEON, 0.72, 0, 0, 0, false);
          }
        }
      }
    }

    // --- 3D Renderers for VIP & VIP PLUS Exclusive Skins ---
    _drawSpecialVipAvatar(e, model, px, py, pz, yaw, legSwing, leftArmPitch, rightArmPitch, hasSpeed, hasGravity, hasBlaster, hasCrown) {
      const fx = Math.sin(yaw), fz = Math.cos(yaw);
      const rx = Math.cos(yaw), rz = -Math.sin(yaw);
      const part = (lx, ly, lz, sx, sy, sz, col, mat, pitch = 0, roll = 0, alpha = 1) => {
        const wx = px + rx * lx + fx * lz;
        const wy = py + ly;
        const wz = pz + rz * lx + fz * lz;
        e.box(wx, wy, wz, sx, sy, sz, col, mat, alpha, pitch, yaw, roll);
      };

      if (model === 'vip_emperor') {
        // ⭐ VIP: Imperador Diamante (Gold + Diamond Armor, Royal Cape, Floating Crown & Diamond Sword)
        part(-0.31, 0.58, 0, 0.54, 1.16, 0.58, '#0288d1', MAT.METAL, legSwing);
        part( 0.31, 0.58, 0, 0.54, 1.16, 0.58, '#0288d1', MAT.METAL, -legSwing);
        part(0, 1.74, 0, 1.24, 1.22, 0.68, '#ffd54f', MAT.METAL);
        part(0, 1.80, 0.36, 0.62, 0.62, 0.14, '#00f5ff', MAT.NEON, 0, 0.785); // Glowing Diamond Core
        part(0, 1.26, -0.44, 1.18, 1.68, 0.12, '#ffb300', MAT.SMOOTH, 0.14); // Royal Gold Cape
        // Golden Pauldrons
        part(-0.90, 2.22, 0, 0.68, 0.46, 0.76, '#ffd54f', MAT.METAL, 0, 0.2);
        part( 0.90, 2.22, 0, 0.68, 0.46, 0.76, '#ffd54f', MAT.METAL, 0, -0.2);
        part(-0.86, 1.62, 0, 0.46, 1.06, 0.52, '#ffca28', MAT.METAL, leftArmPitch);
        part( 0.86, 1.62, 0, 0.46, 1.06, 0.52, '#ffca28', MAT.METAL, rightArmPitch);
        // Head + Crown + Floating VIP Halo
        part(0, 2.74, 0, 0.88, 0.84, 0.86, '#ffe082', MAT.SMOOTH);
        part(0, 2.80, 0.44, 0.72, 0.22, 0.08, '#00f5ff', MAT.NEON);
        part(0, 3.30, 0, 0.96, 0.36, 0.96, '#ffd43b', MAT.METAL);
        part(0, 3.55, 0, 0.42, 0.34, 0.42, '#00f5ff', MAT.NEON);
        e.cyl(px, py + 3.9 + Math.sin(this.time * 4) * 0.12, pz, 0.72, 0.09, '#ffd43b', MAT.NEON);
        // Diamond Broadsword
        if (!hasBlaster) {
          const swP = -0.28 + rightArmPitch * 0.45;
          part(0.92, 1.18, 0.42, 0.14, 0.14, 0.52, '#ffd43b', MAT.METAL, swP);
          part(0.92, 1.27, 0.70, 0.58, 0.18, 0.16, '#ffd43b', MAT.METAL, swP);
          part(0.92, 1.54, 1.62, 0.14, 0.28, 1.85, '#00f5ff', MAT.NEON, swP);
        }
      } else if (model === 'vip_plus_dragon') {
        // 💎 VIP PLUS #1: Dragão Galáctico (Cosmic Armor + Flapping Rainbow Dragon Wings + Galactic Blade)
        part(-0.31, 0.58, 0, 0.54, 1.16, 0.58, '#1a237e', MAT.METAL, legSwing);
        part( 0.31, 0.58, 0, 0.54, 1.16, 0.58, '#1a237e', MAT.METAL, -legSwing);
        part(0, 1.74, 0, 1.26, 1.22, 0.70, '#311b92', MAT.METAL);
        part(0, 1.80, 0.38, 0.74, 0.74, 0.14, '#ffffff', MAT.RAINBOW, 0, 0.785);
        // Flapping Cosmic Rainbow Dragon Wings!
        const flap = Math.sin(this.time * 6.5) * 0.25;
        part(-1.35, 2.20, -0.58, 1.85, 0.95, 0.16, '#ffffff', MAT.RAINBOW, 0.15, 0.38 + flap, 0.92);
        part( 1.35, 2.20, -0.58, 1.85, 0.95, 0.16, '#ffffff', MAT.RAINBOW, 0.15, -0.38 - flap, 0.92);
        part(-1.85, 2.75, -0.68, 1.05, 0.52, 0.14, '#00f5ff', MAT.NEON, 0.15, 0.52 + flap, 0.85);
        part( 1.85, 2.75, -0.68, 1.05, 0.52, 0.14, '#00f5ff', MAT.NEON, 0.15, -0.52 - flap, 0.85);
        // Arms & Rainbow Pauldrons
        part(-0.92, 2.24, 0, 0.72, 0.48, 0.80, '#651fff', MAT.METAL, 0, 0.24);
        part( 0.92, 2.24, 0, 0.72, 0.48, 0.80, '#651fff', MAT.METAL, 0, -0.24);
        part(-0.88, 1.62, 0, 0.46, 1.06, 0.52, '#4527a0', MAT.METAL, leftArmPitch);
        part( 0.88, 1.62, 0, 0.46, 1.06, 0.52, '#4527a0', MAT.METAL, rightArmPitch);
        // Horned Dragon Helmet
        part(0, 2.78, 0, 0.90, 0.86, 0.90, '#311b92', MAT.METAL);
        part(0, 2.82, 0.46, 0.74, 0.24, 0.09, '#00f5ff', MAT.NEON);
        part(-0.52, 3.40, -0.10, 0.22, 0.82, 0.24, '#ffffff', MAT.RAINBOW, -0.2, 0.35);
        part( 0.52, 3.40, -0.10, 0.22, 0.82, 0.24, '#ffffff', MAT.RAINBOW, -0.2, -0.35);
        // Cosmic Rainbow Sword
        if (!hasBlaster) {
          const swP = -0.28 + rightArmPitch * 0.45;
          part(0.94, 1.18, 0.42, 0.14, 0.14, 0.55, '#651fff', MAT.METAL, swP);
          part(0.94, 1.27, 0.72, 0.64, 0.20, 0.18, '#00f5ff', MAT.NEON, swP);
          part(0.94, 1.56, 1.68, 0.16, 0.32, 1.98, '#ffffff', MAT.RAINBOW, swP);
        }
      } else if (model === 'vip_plus_plasma') {
        // 💎 VIP PLUS #2: Titã de Plasma (Obsidian + Blazing Solar Fire Armor + 2 Orbiting Plasma Orbs!)
        part(-0.31, 0.58, 0, 0.54, 1.16, 0.58, '#212121', MAT.METAL, legSwing);
        part( 0.31, 0.58, 0, 0.54, 1.16, 0.58, '#212121', MAT.METAL, -legSwing);
        part(0, 1.74, 0, 1.28, 1.24, 0.72, '#1e2229', MAT.METAL);
        part(0, 1.82, 0.38, 0.68, 0.68, 0.16, '#ff6d00', MAT.NEON);
        part(0, 1.82, 0.44, 0.36, 0.36, 0.12, '#fff59d', MAT.NEON);
        // Blazing Magma Shoulder Flames & Jetpack Flame Cape
        part(-0.96, 2.26, 0, 0.76, 0.54, 0.84, '#ff3d00', MAT.NEON, 0, 0.26);
        part( 0.96, 2.26, 0, 0.76, 0.54, 0.84, '#ff3d00', MAT.NEON, 0, -0.26);
        part(0, 1.55, -0.48, 0.92, 1.25, 0.24, '#ff6d00', MAT.NEON, 0.12, 0, 0.85);
        part(-0.88, 1.62, 0, 0.46, 1.06, 0.52, '#263238', MAT.METAL, leftArmPitch);
        part( 0.88, 1.62, 0, 0.46, 1.06, 0.52, '#263238', MAT.METAL, rightArmPitch);
        // Plasma Helmet + Fire Crest
        part(0, 2.78, 0, 0.90, 0.86, 0.90, '#1e2229', MAT.METAL);
        part(0, 2.82, 0.46, 0.76, 0.24, 0.09, '#ffd740', MAT.NEON);
        part(0, 3.38, 0, 0.24, 0.58, 0.88, '#ff6d00', MAT.NEON);
        // 2 Orbiting Solar Plasma Orbs!
        for (let k = 0; k < 2; k++) {
          const oa = this.time * 3.4 + k * Math.PI;
          e.box(px + Math.cos(oa) * 1.75, py + 2.1 + Math.sin(this.time * 5 + k) * 0.25, pz + Math.sin(oa) * 1.75, 0.42, 0.42, 0.42, '#ff9100', MAT.NEON, 1, this.time * 4, this.time * 3, 0);
        }
        // Blazing Solar Plasma Blade
        if (!hasBlaster) {
          const swP = -0.28 + rightArmPitch * 0.45;
          part(0.94, 1.18, 0.42, 0.14, 0.14, 0.55, '#212121', MAT.METAL, swP);
          part(0.94, 1.27, 0.72, 0.62, 0.20, 0.18, '#ffd740', MAT.NEON, swP);
          part(0.94, 1.56, 1.68, 0.18, 0.34, 1.95, '#ff6d00', MAT.NEON, swP);
        }
      }

      // Coils, Blaster & Rebirth Crown support on all VIP skins
      if (hasSpeed) part(0.90, 1.48, 0, 0.60, 0.16, 0.66, '#ff3b30', MAT.NEON, rightArmPitch);
      if (hasGravity) part(-0.90, 1.48, 0, 0.60, 0.16, 0.66, '#2979ff', MAT.NEON, leftArmPitch);
      if (hasBlaster) {
        part(0.90, 1.58, 0.55, 0.24, 0.26, 0.85, '#1e272e', MAT.METAL, 0);
        part(0.90, 1.62, 0.92, 0.18, 0.16, 0.35, '#00f5ff', MAT.NEON, 0);
      }
      if (hasCrown) part(0, 3.85, 0, 0.72, 0.26, 0.72, '#ffd43b', MAT.NEON);
    }

    _drawPlayerAvatar(e) {
      const p = this.player;
      const av = this.getAvatarPreset();
      this._drawAvatarInstance(
        e, av, p.x, p.y, p.z, p.yaw,
        p.onGround, p.walkPhase, p.armSwing, p.fireAnim,
        !!(this.state.unlocked.speed_coil && this.state.speedCoilOn),
        !!(this.state.unlocked.gravity_coil && this.state.gravityCoilOn),
        !!(this.state.unlocked.blaster_gear && this.state.blasterOn),
        this.state.rebirths > 0,
        this.state.equippedWeapon || 'default'
      );
    }

    _drawRemotePlayers(e) {
      if (!this.mp || !this.mp.connected) return;
      for (const peer of this.mp.peers.values()) {
        const av = window.AVATAR_PRESETS.find((a) => a.id === peer.avatarId) || window.AVATAR_PRESETS[0];
        this._drawAvatarInstance(
          e, av, peer.x, peer.y, peer.z, peer.yaw,
          peer.onGround, peer.walkPhase, peer.armSwing, peer.fireAnim,
          peer.speedCoil, peer.gravityCoil, peer.blaster, peer.rebirths > 0,
          peer.weaponId || 'default'
        );
      }
    }

    // --- 3D Equipped Rare Weapon Renderer (Held in Hero's Right Hand!) ---
    _drawEquippedWeapon3D(e, weaponId, px, py, pz, yaw, rightArmPitch) {
      if (!weaponId || weaponId === 'default') return;
      const fx = Math.sin(yaw), fz = Math.cos(yaw);
      const rx = Math.cos(yaw), rz = -Math.sin(yaw);
      const wp = (lx, ly, lz, sx, sy, sz, col, mat, pitch = 0) => {
        e.box(px + rx * lx + fx * lz, py + ly, pz + rz * lx + fz * lz, sx, sy, sz, col, mat, 1, pitch, yaw, 0);
      };
      const swP = -0.24 + rightArmPitch * 0.45;

      if (weaponId === 'lightning_cannon') {
        wp(0.96, 1.56, 0.72, 0.34, 0.36, 1.35, '#1e293b', MAT.METAL, 0);
        wp(0.96, 1.66, 1.25, 0.24, 0.24, 0.78, '#ffe44d', MAT.NEON, 0);
      } else if (weaponId === 'emerald_bow') {
        wp(0.98, 1.62, 0.78, 0.14, 1.75, 0.22, '#00c853', MAT.METAL, 0);
        wp(0.98, 2.35, 0.56, 0.14, 0.55, 0.16, '#00ff88', MAT.NEON, 0.45);
        wp(0.98, 0.90, 0.56, 0.14, 0.55, 0.16, '#00ff88', MAT.NEON, -0.45);
        wp(0.98, 1.62, 1.18, 0.10, 0.10, 1.25, '#69f0ae', MAT.NEON, 0);
      } else if (weaponId === 'imperial_saber') {
        // Curved Imperial Samurai Sabre (matches uploaded image: grey hilt, red tassel, gold guard, curved silver/white blade!)
        wp(0.98, 1.08, 0.18, 0.18, 0.22, 0.24, '#e53935', MAT.NEON, swP);   // Red tassel at pommel
        wp(0.98, 1.20, 0.48, 0.14, 0.14, 0.62, '#757d88', MAT.SMOOTH, swP); // Grey wrapped hilt
        wp(0.98, 1.32, 0.82, 0.44, 0.44, 0.12, '#ffd54f', MAT.METAL, swP);  // Golden round tsuba guard
        wp(0.98, 1.54, 1.58, 0.10, 0.26, 1.48, '#b0b8c4', MAT.METAL, swP);  // Steel blade spine
        wp(0.98, 1.48, 1.58, 0.12, 0.12, 1.46, '#ffffff', MAT.NEON, swP);   // Bright wavy hamon edge
        wp(0.98, 1.88, 2.38, 0.10, 0.24, 0.72, '#ffffff', MAT.METAL, swP - 0.38); // Curved upward tip!
      } else if (weaponId === 'dual_sabers') {
        // DUAL WIELD Curved Ruby & Gold Imperial Sabres (Right Hand + Left Hand!)
        for (const side of [1, -1]) {
          const sx = side * 0.98;
          const pA = side === 1 ? swP : (-0.24 - rightArmPitch * 0.35);
          wp(sx, 1.08, 0.18, 0.18, 0.22, 0.24, '#ff1744', MAT.NEON, pA);    // Crimson tassel
          wp(sx, 1.20, 0.48, 0.14, 0.14, 0.62, '#4a4e57', MAT.SMOOTH, pA);  // Wrapped hilt
          wp(sx, 1.32, 0.82, 0.46, 0.46, 0.12, '#ffd54f', MAT.METAL, pA);   // Gold guard
          wp(sx, 1.54, 1.58, 0.11, 0.28, 1.52, '#c62828', MAT.METAL, pA);   // Ruby blade body
          wp(sx, 1.48, 1.58, 0.13, 0.13, 1.50, '#ff5252', MAT.NEON, pA);    // Glowing ruby edge
          wp(sx, 1.88, 2.40, 0.11, 0.24, 0.74, '#ffd740', MAT.NEON, pA - 0.38); // Curved golden tip!
        }
      } else if (weaponId === 'galactic_katana') {
        wp(0.98, 1.22, 0.42, 0.14, 0.14, 0.56, '#311b92', MAT.METAL, swP);
        wp(0.98, 1.32, 0.72, 0.52, 0.14, 0.14, '#00f5ff', MAT.NEON, swP);
        wp(0.98, 1.62, 1.72, 0.12, 0.22, 2.25, '#ffffff', MAT.RAINBOW, swP);
      } else if (weaponId === 'crystal_hammer') {
        wp(1.0, 1.48, 0.75, 0.18, 0.18, 2.2, '#475569', MAT.METAL, swP);
        wp(1.0, 1.88, 1.85, 1.18, 0.68, 0.68, '#38e8ff', MAT.NEON, swP);
        wp(1.0, 1.88, 1.85, 0.62, 0.76, 0.76, '#ffffff', MAT.METAL, swP);
      } else if (weaponId === 'volcano_sword') {
        wp(1.0, 1.22, 0.42, 0.16, 0.16, 0.58, '#261410', MAT.METAL, swP);
        wp(1.0, 1.32, 0.74, 0.72, 0.22, 0.20, '#ffab00', MAT.METAL, swP);
        wp(1.0, 1.62, 1.78, 0.18, 0.42, 2.15, '#ff5722', MAT.NEON, swP);
        wp(1.0, 1.62, 1.75, 0.22, 0.18, 1.75, '#fff176', MAT.NEON, swP);
      } else if (weaponId === 'dragon_trident') {
        wp(1.0, 1.45, 0.72, 0.16, 0.16, 2.45, '#ffd740', MAT.METAL, swP);
        wp(1.0, 1.84, 1.92, 0.92, 0.16, 0.18, '#ffd740', MAT.METAL, swP);
        wp(1.0, 1.96, 2.25, 0.14, 0.14, 0.85, '#fff59d', MAT.NEON, swP);
        wp(0.62, 1.92, 2.15, 0.12, 0.12, 0.65, '#ffab00', MAT.NEON, swP);
        wp(1.38, 1.92, 2.15, 0.12, 0.12, 0.65, '#ffab00', MAT.NEON, swP);
      } else if (weaponId === 'glacial_axe') {
        wp(1.0, 1.48, 0.75, 0.16, 0.16, 2.25, '#0288d1', MAT.METAL, swP);
        wp(1.0, 1.85, 1.85, 1.15, 0.76, 0.24, '#40f0ff', MAT.NEON, swP);
        wp(1.0, 1.85, 1.88, 0.65, 0.36, 0.28, '#ffffff', MAT.METAL, swP);
      } else if (weaponId === 'nightfall_mace') {
        wp(1.02, 1.50, 0.78, 0.18, 0.18, 2.35, '#313644', MAT.METAL, swP);
        wp(1.02, 1.88, 1.92, 0.64, 0.64, 0.85, '#858e9e', MAT.METAL, swP);
        wp(1.02, 1.88, 1.98, 0.82, 0.28, 0.55, '#d39bff', MAT.NEON, swP);
        wp(1.02, 1.88, 1.98, 0.28, 0.82, 0.55, '#d39bff', MAT.NEON, swP);
      } else if (weaponId === 'rainbow_hyper') {
        wp(0.98, 1.58, 0.82, 0.46, 0.46, 1.65, '#ffffff', MAT.RAINBOW, 0);
        wp(0.84, 1.64, 1.68, 0.18, 0.18, 0.72, '#00f5ff', MAT.NEON, 0);
        wp(1.12, 1.64, 1.68, 0.18, 0.18, 0.72, '#ff4df0', MAT.NEON, 0);
      } else if (weaponId === 'eclipse_scythe') {
        // ✨ SECRETA: Half-Solar-Gold / Half-Lunar-Violet Eclipse Scythe!
        wp(1.02, 1.50, 0.82, 0.18, 0.18, 2.75, '#1b0c30', MAT.METAL, swP);
        wp(1.02, 2.15, 2.18, 1.48, 0.42, 0.26, '#ffab00', MAT.NEON, swP);
        wp(1.02, 2.02, 2.25, 1.25, 0.24, 0.22, '#b366ff', MAT.NEON, swP);
        wp(1.02, 2.18, 2.12, 0.42, 0.42, 0.36, '#ffd740', MAT.METAL, swP);
      } else if (weaponId === 'infinity_blade') {
        // 🌌 IMPOSSÍVEL: Colossal Obsidian-Rainbow Infinity Greatsword + Orbiting Gems!
        wp(1.02, 1.24, 0.44, 0.18, 0.18, 0.62, '#120824', MAT.METAL, swP);
        wp(1.02, 1.38, 0.78, 0.92, 0.28, 0.24, '#ffd740', MAT.METAL, swP);
        wp(1.02, 1.78, 1.98, 0.22, 0.56, 2.55, '#ffffff', MAT.RAINBOW, swP);
        wp(1.02, 1.78, 1.98, 0.28, 0.20, 2.15, '#ffd740', MAT.NEON, swP);
      } else if (weaponId === 'icon_scepter') {
        // 💠 ICON: Sovereign Diamond-Gold ICON Scepter + Spinning Diamond Crown Crystal!
        wp(1.02, 1.52, 0.86, 0.20, 0.20, 2.85, '#ffd740', MAT.METAL, swP);
        wp(1.02, 2.08, 2.28, 0.88, 0.88, 0.30, '#00f5ff', MAT.NEON, swP);
        wp(1.02, 2.12, 2.38, 0.54, 0.54, 0.54, '#ffffff', MAT.RAINBOW, this.time * 3);
        wp(1.02, 1.92, 2.02, 1.15, 0.24, 0.24, '#ffd740', MAT.NEON, swP);
      } else if (weaponId === 'goat_gun') {
        // 🐐 ARMA CABRA (GOAT): Golden-White 3D Goat Head Cannon with curved horns, goatee beard & glowing snout!
        wp(1.00, 1.56, 0.82, 0.52, 0.52, 1.15, '#f5f5f5', MAT.STUD, 0);    // White Goat Head Cannon
        wp(1.00, 1.50, 1.48, 0.42, 0.38, 0.52, '#ffffff', MAT.SMOOTH, 0);  // Goat Snout Barrel
        wp(1.00, 1.24, 1.46, 0.22, 0.30, 0.24, '#e2e8f0', MAT.SMOOTH, 0);  // Cute Goat Beard (Goatee)!
        wp(1.00, 1.52, 1.76, 0.28, 0.24, 0.12, '#ffd740', MAT.NEON, 0);    // Glowing Laser Mouth
        wp(0.72, 1.66, 1.18, 0.12, 0.14, 0.12, '#1a1a1a', MAT.SMOOTH, 0);  // Left Eye
        wp(1.28, 1.66, 1.18, 0.12, 0.14, 0.12, '#1a1a1a', MAT.SMOOTH, 0);  // Right Eye
        wp(0.76, 2.04, 0.65, 0.16, 0.62, 0.18, '#ffd740', MAT.METAL, -0.45); // Left Curved Gold Goat Horn!
        wp(1.24, 2.04, 0.65, 0.16, 0.62, 0.18, '#ffd740', MAT.METAL, -0.45); // Right Curved Gold Goat Horn!
        wp(0.62, 1.62, 0.78, 0.28, 0.14, 0.16, '#e2e8f0', MAT.SMOOTH, 0);  // Left Floppy Ear
        wp(1.38, 1.62, 0.78, 0.28, 0.14, 0.16, '#e2e8f0', MAT.SMOOTH, 0);  // Right Floppy Ear
      } else if (weaponId === 'hyper_cannon') {
        // ⚡ ARMA HIPER: Futuristic Twin-Barrel Hyper Railgun + 3 Glowing Hyper-Coils + Spinning Reactor Core!
        wp(1.00, 1.56, 0.88, 0.56, 0.54, 1.85, '#120828', MAT.METAL, 0);   // Main Obsidian Railgun Chassis
        wp(1.00, 1.62, 0.65, 0.68, 0.64, 0.20, '#ff00ff', MAT.NEON, 0);    // Hyper-Coil 1
        wp(1.00, 1.62, 1.05, 0.68, 0.64, 0.20, '#00f5ff', MAT.NEON, 0);    // Hyper-Coil 2
        wp(1.00, 1.62, 1.45, 0.68, 0.64, 0.20, '#ffd740', MAT.NEON, 0);    // Hyper-Coil 3
        wp(0.82, 1.60, 2.05, 0.18, 0.18, 1.05, '#00f5ff', MAT.NEON, 0);    // Left Overcharged Hyper Barrel
        wp(1.18, 1.60, 2.05, 0.18, 0.18, 1.05, '#ff00ff', MAT.NEON, 0);    // Right Overcharged Hyper Barrel
        wp(1.00, 2.05, 1.05, 0.44, 0.44, 0.44, '#ffffff', MAT.RAINBOW, this.time * 5); // Spinning Hyper Core!
      } else if (weaponId === 'adm_banhammer') {
        // 🛡️ MARTELO BAN ADM: Colossal Roblox Admin Ban Hammer in Hero's Hand!
        wp(1.02, 1.56, 1.25, 0.22, 0.22, 2.75, '#ffd740', MAT.METAL, -0.25); // Long Gold Shaft
        wp(1.02, 2.05, 2.45, 1.65, 0.88, 0.92, '#ff1744', MAT.NEON, -0.25);  // Giant Crimson BAN Hammer Head!
        wp(1.02, 2.05, 2.45, 1.78, 0.28, 0.98, '#ffd740', MAT.METAL, -0.25); // Gold Owner Trim
        wp(1.02, 2.05, 2.45, 0.44, 0.96, 0.98, '#00ff66', MAT.NEON, -0.25);  // Glowing Matrix ADM Band
        wp(1.02, 2.66, 2.45, 0.46, 0.46, 0.46, '#ffffff', MAT.RAINBOW, this.time * 6); // Spinning Admin Core!
      } else if (weaponId === 'cr7_ball_cannon') {
        // ⚽ CANHÃO BOLA DE OURO CR7: Portugal Crimson/Green/Gold Launcher + Spinning Golden Soccer Ball!
        wp(1.00, 1.56, 0.92, 0.58, 0.56, 1.95, '#d50000', MAT.METAL, 0);     // Crimson Portugal Barrel
        wp(1.00, 1.60, 0.65, 0.66, 0.62, 0.24, '#00c853', MAT.NEON, 0);      // Emerald Band
        wp(1.00, 1.60, 1.25, 0.68, 0.64, 0.24, '#ffd740', MAT.METAL, 0);     // Gold #7 Ring
        wp(1.00, 1.62, 2.25, 0.72, 0.72, 0.72, '#ffd740', MAT.NEON, this.time * 7); // Spinning Golden Soccer Ball!
        wp(1.00, 1.62, 2.25, 0.78, 0.26, 0.26, '#111111', MAT.SMOOTH, this.time * 7);
      } else if (weaponId === 'turbo_blaster') {
        // 🚀 CANHÃO TURBO SUPERSÔNICO: Quad-Barrel Jet Turbine Cannon + Afterburner Coils + Spinning Mach Core!
        wp(1.00, 1.56, 0.95, 0.68, 0.58, 2.15, '#0b1d3a', MAT.METAL, 0);     // Sleek Jet Chassis
        wp(1.00, 1.60, 0.50, 0.86, 0.22, 0.95, '#ff6d00', MAT.NEON, 0);      // Turbo Aero Wings
        wp(1.00, 1.60, 1.35, 0.78, 0.68, 0.24, '#00e5ff', MAT.NEON, 0);      // Mach Ring 1
        wp(0.76, 1.72, 2.25, 0.16, 0.16, 1.15, '#00e5ff', MAT.NEON, 0);      // Quad Turbo Barrel 1
        wp(1.24, 1.72, 2.25, 0.16, 0.16, 1.15, '#ff6d00', MAT.NEON, 0);      // Quad Turbo Barrel 2
        wp(0.76, 1.44, 2.25, 0.16, 0.16, 1.15, '#ff6d00', MAT.NEON, 0);      // Quad Turbo Barrel 3
        wp(1.24, 1.44, 2.25, 0.16, 0.16, 1.15, '#00e5ff', MAT.NEON, 0);      // Quad Turbo Barrel 4
        wp(1.00, 2.12, 1.05, 0.48, 0.48, 0.48, '#ffffff', MAT.RAINBOW, this.time * 9); // Supersonic Turbine Core!
      }
    }

    _drawAvatarInstance(e, av, px, py, pz, yaw, onGround, walkPhase, armSwing, fireAnim, hasSpeed, hasGravity, hasBlaster, hasCrown, weaponId = 'default') {
      const fx = Math.sin(yaw), fz = Math.cos(yaw);
      const rx = Math.cos(yaw), rz = -Math.sin(yaw);

      const swing = Math.sin(walkPhase) * 0.65 * armSwing;
      const legSwing = onGround ? swing : 0.45;
      const rightArmPitch = fireAnim > 0 ? -1.45 : (onGround ? -swing : -0.6);
      const leftArmPitch = onGround ? swing : -0.6;
      const hasRareW = weaponId && weaponId !== 'default';

      if (av.tier === 'legend_boss' && av.specialModel) {
        // Play as one of the 6 Football Legend Bosses (Beckham, Messi, Neymar, Pelé, Ronaldinho, Mbappé!)
        const bKey = av.specialModel.replace('_skin', '');
        this._drawLegendBoss(e, {
          x: px, y: py, z: pz,
          yaw, scale: 1.32,
          phase: walkPhase,
          hitFlash: 0,
          shieldTimer: 0,
          casting: fireAnim > 0 ? { type: 'slam', timer: fireAnim } : null
        }, bKey);
        if (hasRareW) this._drawEquippedWeapon3D(e, weaponId, px, py, pz, yaw, rightArmPitch);
        return;
      }

      if (av.specialModel === 'secret_cr7_skin') {
        // Play as ⚽ CRISTIANO RONALDO (CR7 — 10% Drop!)
        this._drawSecretCr7Boss(e, {
          x: px, y: py, z: pz,
          yaw, scale: 1.32,
          phase: walkPhase,
          hitFlash: 0,
          shieldTimer: 0,
          casting: fireAnim > 0 ? { type: 'slam', timer: fireAnim } : null
        });
        if (hasRareW) this._drawEquippedWeapon3D(e, weaponId, px, py, pz, yaw, rightArmPitch);
        return;
      }

      if (av.specialModel === 'secret_adm_skin') {
        // Play as 🛡️ BOSS ADM SUPREMO (8% Drop!)
        this._drawSecretAdmBoss(e, {
          x: px, y: py, z: pz,
          yaw, scale: 1.35,
          phase: walkPhase,
          hitFlash: 0,
          shieldTimer: 0,
          casting: fireAnim > 0 ? { type: 'slam', timer: fireAnim } : null
        });
        if (hasRareW) this._drawEquippedWeapon3D(e, weaponId, px, py, pz, yaw, rightArmPitch);
        return;
      }

      if (av.specialModel === 'secret_hyper_skin') {
        // Play as ⚡ BOSS HIPER SUPREMO (6% Drop!)
        this._drawSecretHyperBoss(e, {
          x: px, y: py, z: pz,
          yaw, scale: 1.32,
          phase: walkPhase,
          hitFlash: 0,
          shieldTimer: 0,
          casting: fireAnim > 0 ? { type: 'slam', timer: fireAnim } : null
        });
        if (hasRareW) this._drawEquippedWeapon3D(e, weaponId, px, py, pz, yaw, rightArmPitch);
        return;
      }

      if (av.specialModel === 'secret_goat_skin') {
        // Play as 🐐 BOSS CABRA (GOAT — 8% Drop!)
        this._drawSecretGoatBoss(e, {
          x: px, y: py, z: pz,
          yaw, scale: 1.28,
          phase: walkPhase,
          hitFlash: 0,
          shieldTimer: 0,
          casting: fireAnim > 0 ? { type: 'slam', timer: fireAnim } : null
        });
        if (hasRareW) this._drawEquippedWeapon3D(e, weaponId, px, py, pz, yaw, rightArmPitch);
        return;
      }

      if (av.specialModel === 'secret_icon_skin') {
        // Play as BOSS SECRETO ICON: Soberano ICON (5% Drop!)
        this._drawSecretIconBoss(e, {
          x: px, y: py, z: pz,
          yaw, scale: 1.30,
          phase: walkPhase,
          hitFlash: 0,
          shieldTimer: 0,
          casting: fireAnim > 0 ? { type: 'slam', timer: fireAnim } : null
        });
        if (hasRareW) this._drawEquippedWeapon3D(e, weaponId, px, py, pz, yaw, rightArmPitch);
        return;
      }

      if (av.specialModel === 'secret_eclipse_skin') {
        // Play as Secret Boss #3: Imperador Eclipse (6% Drop!)
        this._drawSecretEclipseBoss(e, {
          x: px, y: py, z: pz,
          yaw, scale: 1.26,
          phase: walkPhase,
          hitFlash: 0,
          shieldTimer: 0,
          casting: fireAnim > 0 ? { type: 'slam', timer: fireAnim } : null
        });
        if (hasRareW) this._drawEquippedWeapon3D(e, weaponId, px, py, pz, yaw, rightArmPitch);
        return;
      }

      if (av.specialModel === 'secret_dragon_skin') {
        // Play as Secret Boss #2: Dragão Galáctico Supremo (4% Drop!)
        this._drawSecretDragonBoss(e, {
          x: px, y: py, z: pz,
          yaw, scale: 1.24,
          phase: walkPhase,
          hitFlash: 0,
          shieldTimer: 0,
          casting: fireAnim > 0 ? { type: 'slam', timer: fireAnim } : null
        });
        if (hasRareW) this._drawEquippedWeapon3D(e, weaponId, px, py, pz, yaw, rightArmPitch);
        return;
      }

      if (av.specialModel === 'secret_void_skin') {
        // Play as the Secret Boss (Entidade do Vazio — 4% Drop!)
        this._drawSecretVoidBoss(e, {
          x: px, y: py, z: pz,
          yaw, scale: 1.22,
          phase: walkPhase,
          hitFlash: 0,
          shieldTimer: 0,
          casting: fireAnim > 0 ? { type: 'slam', timer: fireAnim } : null
        });
        if (hasRareW) this._drawEquippedWeapon3D(e, weaponId, px, py, pz, yaw, rightArmPitch);
        return;
      }

      if (av.specialModel === 'boss_overlord') {
        this._drawFinalBoss(e, {
          x: px, y: py, z: pz,
          yaw, scale: 1.18,
          phase: walkPhase,
          hitFlash: 0,
          shieldTimer: 0,
          casting: fireAnim > 0 ? { type: 'slam', timer: fireAnim } : null
        });
        if (hasRareW) this._drawEquippedWeapon3D(e, weaponId, px, py, pz, yaw, rightArmPitch);
        return;
      }

      if (av.specialModel) {
        this._drawSpecialVipAvatar(
          e, av.specialModel, px, py, pz, yaw,
          legSwing, leftArmPitch, rightArmPitch,
          hasSpeed, hasGravity, hasBlaster && !hasRareW, hasCrown
        );
        if (hasRareW) this._drawEquippedWeapon3D(e, weaponId, px, py, pz, yaw, rightArmPitch);
        return;
      }

      if (av.isKnight) {
        this._drawKnightCharacter(
          e, px, py, pz, yaw, 1.0,
          legSwing, leftArmPitch, rightArmPitch,
          hasSpeed, hasGravity, hasBlaster && !hasRareW, hasCrown
        );
        if (hasRareW) this._drawEquippedWeapon3D(e, weaponId, px, py, pz, yaw, rightArmPitch);
        return;
      }

      // Helper to place local-space limb relative to avatar origin
      const part = (lx, ly, lz, sx, sy, sz, col, mat, pitch = 0) => {
        const wx = px + rx * lx + fx * lz;
        const wy = py + ly;
        const wz = pz + rz * lx + fz * lz;
        e.box(wx, wy, wz, sx, sy, sz, col, mat, 1, pitch, yaw, 0);
      };

      // R6 Classic Roblox Blocky Avatar!
      part(-0.30, 0.58, 0, 0.52, 1.15, 0.56, av.legs, MAT.SMOOTH, legSwing);
      part( 0.30, 0.58, 0, 0.52, 1.15, 0.56, av.legs, MAT.SMOOTH, -legSwing);
      part(0, 1.72, 0, 1.18, 1.18, 0.62, av.torso, MAT.STUD, 0);
      part(-0.84, 1.72, 0, 0.46, 1.12, 0.52, av.arms, MAT.SMOOTH, leftArmPitch);
      part( 0.84, 1.72, 0, 0.46, 1.12, 0.52, av.arms, MAT.SMOOTH, rightArmPitch);

      if (hasSpeed) {
        part(0.84, 1.48, 0, 0.58, 0.16, 0.64, '#ff3b30', MAT.NEON, rightArmPitch);
        part(0.84, 1.72, 0, 0.58, 0.16, 0.64, '#ff6b6b', MAT.NEON, rightArmPitch);
      }
      if (hasGravity) {
        part(-0.84, 1.48, 0, 0.58, 0.16, 0.64, '#2979ff', MAT.NEON, leftArmPitch);
        part(-0.84, 1.72, 0, 0.58, 0.16, 0.64, '#40e0ff', MAT.NEON, leftArmPitch);
      }
      if (hasRareW) {
        this._drawEquippedWeapon3D(e, weaponId, px, py, pz, yaw, rightArmPitch);
      } else if (hasBlaster) {
        part(0.86, 1.58, 0.55, 0.24, 0.26, 0.85, '#1e272e', MAT.METAL, 0);
        part(0.86, 1.62, 0.92, 0.18, 0.16, 0.35, '#00f5ff', MAT.NEON, 0);
      }

      part(0, 2.72, 0, 0.86, 0.82, 0.84, av.head, MAT.SMOOTH, 0);
      if (av.visor) {
        part(0, 2.78, 0.43, 0.72, 0.22, 0.08, av.visor, MAT.NEON, 0);
      } else {
        part(-0.18, 2.82, 0.43, 0.12, 0.15, 0.06, '#1a1a1a', MAT.SMOOTH, 0);
        part( 0.18, 2.82, 0.43, 0.12, 0.15, 0.06, '#1a1a1a', MAT.SMOOTH, 0);
        part( 0.0,  2.58, 0.43, 0.34, 0.08, 0.06, '#1a1a1a', MAT.SMOOTH, 0);
      }

      if (hasCrown) {
        part(0, 3.28, 0, 0.92, 0.32, 0.92, '#ffd43b', MAT.NEON, 0);
        part(0, 3.52, 0, 0.36, 0.24, 0.36, '#fff59d', MAT.RAINBOW, 0);
      }
    }

    _drawPet(e) {
      if (this.state.unlocked.pet_robo) {
        const pt = this.pet;
        const yaw = this.player.yaw;
        e.box(pt.x, pt.y, pt.z, 0.95, 0.95, 0.95, '#00d2ff', MAT.STUD, 1, 0, yaw, 0);
        e.box(pt.x + Math.sin(yaw) * 0.49, pt.y + 0.08, pt.z + Math.cos(yaw) * 0.49, 0.68, 0.34, 0.08, '#1e272e', MAT.SMOOTH, 1, 0, yaw, 0);
        e.box(pt.x + Math.sin(yaw) * 0.53, pt.y + 0.08, pt.z + Math.cos(yaw) * 0.53, 0.52, 0.14, 0.06, '#69f0ae', MAT.NEON, 1, 0, yaw, 0);
        e.cyl(pt.x, pt.y + 0.68, pt.z, 0.42, 0.1, '#ffd43b', MAT.NEON);
      }

      // Draw Player's Equipped 3D Collectible Pet Squad (up to 12 flying pets!)
      const eq = this.state.equippedPets || [];
      for (let i = 0; i < eq.length; i++) {
        const pos = this.petFollowers[i];
        if (!pos) continue;
        const pet = window.PET_CATALOG.find((x) => x.id === eq[i]);
        if (pet) this._drawCollectiblePet3D(e, pet, pos.x, pos.y, pos.z, this.player.yaw);
      }

      // Also draw Multiplayer Friends' equipped 3D Pets!
      if (this.mp && this.mp.connected) {
        const pOffsets = [
          { side:  1.8, back: -1.5, h: 2.3 },
          { side: -1.8, back: -1.5, h: 2.5 },
          { side:  0.0, back: -2.4, h: 3.0 },
          { side:  3.3, back: -2.6, h: 2.7 },
          { side: -3.3, back: -2.6, h: 2.9 },
          { side:  0.0, back: -4.0, h: 3.7 },
          { side:  2.3, back: -4.2, h: 3.5 },
          { side: -2.3, back: -4.2, h: 3.5 },
          { side:  4.6, back: -3.9, h: 3.2 },
          { side: -4.6, back: -3.9, h: 3.2 },
          { side:  1.5, back: -5.4, h: 4.2 },
          { side: -1.5, back: -5.4, h: 4.2 }
        ];
        for (const peer of this.mp.peers.values()) {
          const pList = peer.pets || [];
          const fx = Math.sin(peer.yaw), fz = Math.cos(peer.yaw);
          const rx = Math.cos(peer.yaw), rz = -Math.sin(peer.yaw);
          for (let i = 0; i < Math.min(12, pList.length); i++) {
            const pet = window.PET_CATALOG.find((x) => x.id === pList[i]);
            if (!pet) continue;
            const off = pOffsets[i];
            const py = peer.y + off.h + Math.sin(this.time * 4 + i * 2) * 0.28;
            this._drawCollectiblePet3D(e, pet, peer.x + rx * off.side + fx * off.back, py, peer.z + rz * off.side + fz * off.back, peer.yaw);
          }
        }
      }
    }

    // --- Detailed 3D Roblox Cube Pet Renderer (Rare, Epic, Legendary, Mythic & Secret!) ---
    _drawCollectiblePet3D(e, pet, x, y, z, yaw) {
      const fx = Math.sin(yaw), fz = Math.cos(yaw);
      const rx = Math.cos(yaw), rz = -Math.sin(yaw);
      const isSecret = pet.rarity === 'secreto';
      const isImpossible = pet.rarity === 'impossivel';
      const isIcon = pet.rarity === 'icon';
      const isGoat = pet.rarity === 'goat';
      const isHyper = pet.rarity === 'hiper';
      const isAdm = pet.rarity === 'adm';
      const isCr7 = pet.rarity === 'cr7';
      const sc = isCr7 ? 1.96 : (isAdm ? 1.92 : (isHyper ? 1.82 : (isGoat ? 1.72 : (isIcon ? 1.62 : (isImpossible ? 1.45 : (isSecret ? 1.24 : (pet.rarity === 'mitico' ? 1.12 : 1.0)))))));
      const pp = (lx, ly, lz, sx, sy, sz, col, mat, pitch = 0, roll = 0) => {
        e.box(x + (rx * lx + fx * lz) * sc, y + ly * sc, z + (rz * lx + fz * lz) * sc, sx * sc, sy * sc, sz * sc, col, mat, 1, pitch, yaw, roll);
      };

      const bodyMat = pet.rainbow ? MAT.RAINBOW : ((isSecret || isImpossible || isIcon) ? MAT.METAL : MAT.STUD);
      // Cute Blocky Pet Cube Body
      pp(0, 0, 0, 0.96, 0.92, 0.96, pet.bodyCol, bodyMat);
      // Glowing Cute Eyes
      pp(-0.22, 0.12, 0.50, 0.16, 0.18, 0.08, pet.eyeCol, MAT.NEON);
      pp( 0.22, 0.12, 0.50, 0.16, 0.18, 0.08, pet.eyeCol, MAT.NEON);

      const flap = Math.sin(this.time * 9) * 0.35;

      if (pet.style === 'dog') {
        pp(-0.56, 0.08, 0.05, 0.22, 0.52, 0.34, '#8d5524', MAT.SMOOTH, 0, 0.15);
        pp( 0.56, 0.08, 0.05, 0.22, 0.52, 0.34, '#8d5524', MAT.SMOOTH, 0, -0.15);
        pp(0, -0.34, 0.0, 1.04, 0.16, 1.04, pet.accentCol, MAT.NEON); // Glowing collar
      } else if (pet.style === 'cat' || pet.style === 'fox') {
        pp(-0.34, 0.62, 0.05, 0.26, 0.38, 0.22, pet.accentCol, MAT.NEON, 0, 0.18);
        pp( 0.34, 0.62, 0.05, 0.26, 0.38, 0.22, pet.accentCol, MAT.NEON, 0, -0.18);
        pp(0, -0.05, -0.68, 0.26, 0.28, 0.58, pet.accentCol, MAT.NEON, 0.35);
      } else if (pet.style === 'panda') {
        pp(-0.38, 0.56, 0, 0.28, 0.28, 0.24, '#1e272e', MAT.SMOOTH);
        pp( 0.38, 0.56, 0, 0.28, 0.28, 0.24, '#1e272e', MAT.SMOOTH);
        pp(0, 0.32, 0, 1.04, 0.18, 1.04, '#ff3838', MAT.NEON); // Ninja headband!
      } else if (pet.style === 'lion') {
        pp(0, 0, 0.28, 1.24, 1.18, 0.36, '#ff9f1a', MAT.STUD); // Golden Mane
        pp(0, 0.66, 0, 0.62, 0.26, 0.62, '#ffd43b', MAT.NEON); // Crown
      } else if (pet.style === 'dragon' || pet.style === 'phoenix' || pet.style === 'king_dragon') {
        // Flapping Pet Wings!
        const wCol = pet.rainbow ? '#ffffff' : pet.accentCol;
        const wMat = pet.rainbow ? MAT.RAINBOW : MAT.NEON;
        pp(-0.92, 0.12, -0.15, 0.95, 0.42, 0.14, wCol, wMat, 0.1, 0.3 + flap);
        pp( 0.92, 0.12, -0.15, 0.95, 0.42, 0.14, wCol, wMat, 0.1, -0.3 - flap);
        pp(-0.34, 0.66, -0.1, 0.18, 0.44, 0.18, pet.accentCol, MAT.NEON, -0.2, 0.25);
        pp( 0.34, 0.66, -0.1, 0.18, 0.44, 0.18, pet.accentCol, MAT.NEON, -0.2, -0.25);
        if (pet.style === 'king_dragon') {
          pp(0, 0.72, 0, 0.72, 0.34, 0.72, '#ffd740', MAT.NEON);
          e.cyl(x, y + 1.15, z, 0.65, 0.08, '#ffd740', MAT.NEON);
        }
      } else if (pet.style === 'unicorn') {
        pp(0, 0.78, 0.34, 0.18, 0.68, 0.18, '#ffd740', MAT.NEON, 0.35); // Spiral Horn
        pp(-0.85, 0.1, -0.1, 0.82, 0.38, 0.12, '#ffffff', MAT.RAINBOW, 0, 0.3 + flap);
        pp( 0.85, 0.1, -0.1, 0.82, 0.38, 0.12, '#ffffff', MAT.RAINBOW, 0, -0.3 - flap);
      } else if (pet.style === 'dominus') {
        // Iconic Secret Roblox Shadow Dominus Pet!
        pp(0, 0.12, -0.04, 1.18, 1.12, 1.12, '#2d1646', MAT.METAL); // Dominus Hood
        pp(0, 0.70, 0, 0.98, 0.20, 0.98, '#d39bff', MAT.NEON);
        pp(-0.98, 0.1, -0.15, 0.98, 0.52, 0.14, '#c77dff', MAT.NEON, 0, 0.35 + flap);
        pp( 0.98, 0.1, -0.15, 0.98, 0.52, 0.14, '#c77dff', MAT.NEON, 0, -0.35 - flap);
        // 3 Orbiting Violet Crystals!
        for (let c = 0; c < 3; c++) {
          const a = this.time * 3.5 + (c / 3) * Math.PI * 2;
          e.box(x + Math.cos(a) * 1.1, y + Math.sin(this.time * 5 + c) * 0.25, z + Math.sin(a) * 1.1, 0.24, 0.38, 0.24, '#e0aaff', MAT.NEON, 1, a, a, 0);
        }
      } else if (pet.style === 'galaxy_god') {
        // 🌌 IMPOSSÍVEL #1: Deus Galáctico (4 Flapping Rainbow Wings + Dual Planetary Rings + 6 Star Crystals!)
        pp(-1.05, 0.28, -0.15, 1.2, 0.45, 0.14, '#ffffff', MAT.RAINBOW, 0.1, 0.42 + flap);
        pp( 1.05, 0.28, -0.15, 1.2, 0.45, 0.14, '#ffffff', MAT.RAINBOW, 0.1, -0.42 - flap);
        pp(-0.95, -0.22, -0.18, 0.95, 0.35, 0.12, '#00f5ff', MAT.NEON, 0.1, 0.22 - flap * 0.6);
        pp( 0.95, -0.22, -0.18, 0.95, 0.35, 0.12, '#00f5ff', MAT.NEON, 0.1, -0.22 + flap * 0.6);
        pp(0, 0.78, 0, 0.85, 0.36, 0.85, '#ffd740', MAT.NEON); // Triple Crown
        e.cyl(x, y, z, 1.45, 0.08, '#ffd740', MAT.NEON, 0.9, 0.55, this.time * 2.4, 0);
        e.cyl(x, y, z, 1.45, 0.08, '#00f5ff', MAT.NEON, 0.9, -0.55, -this.time * 2.4, 0);
        for (let c = 0; c < 6; c++) {
          const a = this.time * 3.0 + (c / 6) * Math.PI * 2;
          e.box(x + Math.cos(a) * 1.55, y + Math.sin(this.time * 4 + c) * 0.45, z + Math.sin(a) * 1.55, 0.24, 0.24, 0.24, c % 2 === 0 ? '#ffd740' : '#00f5ff', MAT.NEON, 1, a, a, 0);
        }
      } else if (pet.style === 'infinity_titan') {
        // ☄️ IMPOSSÍVEL #2: Titã do Infinito (Void Obsidian + Spectral Flame Horns + Rainbow Wings + 8 Infinity Gems!)
        pp(0, 0.08, -0.04, 1.24, 1.18, 1.16, '#1a0b2e', MAT.METAL);
        pp(0, 0.05, 0.58, 0.44, 0.44, 0.12, '#ffffff', MAT.RAINBOW, 0, 0.785); // Infinity Core Gem
        pp(-0.55, 0.95, -0.05, 0.22, 0.95, 0.22, '#ffd740', MAT.NEON, -0.15, 0.28); // Twin Golden-Flame Horns
        pp( 0.55, 0.95, -0.05, 0.22, 0.95, 0.22, '#ffd740', MAT.NEON, -0.15, -0.28);
        pp(-1.25, 0.15, -0.18, 1.45, 0.65, 0.15, '#ffffff', MAT.RAINBOW, 0.1, 0.35 + flap);
        pp( 1.25, 0.15, -0.18, 1.45, 0.65, 0.15, '#ffffff', MAT.RAINBOW, 0.1, -0.35 - flap);
        e.cyl(x, y + 1.45, z, 1.05, 0.10, '#ffd740', MAT.NEON, 0.95, 0.15, this.time * 3.0, 0);
        const gemCols = ['#ff1744', '#ff9100', '#ffd740', '#00e676', '#00e5ff', '#2979ff', '#d500f9', '#ffffff'];
        for (let g = 0; g < 8; g++) {
          const a = -this.time * 3.4 + (g / 8) * Math.PI * 2;
          e.box(x + Math.cos(a) * 1.7, y + Math.sin(this.time * 5 + g) * 0.4, z + Math.sin(a) * 1.7, 0.28, 0.36, 0.28, gemCols[g], MAT.NEON, 1, a, a, 0);
        }
      } else if (pet.style === 'tony_dog') {
        // 🐶 Tony — Black & White Border Collie (ICON Pet with white blaze, white chest ruff, perky black ears, white-tipped wagging tail, crown & wings!)
        pp(0, 0.12, 0.49, 0.24, 0.62, 0.08, '#ffffff', MAT.SMOOTH);        // Classic Border Collie white forehead blaze!
        pp(0, -0.14, 0.55, 0.48, 0.34, 0.26, '#ffffff', MAT.SMOOTH);       // White muzzle/snout
        pp(0, -0.32, 0.48, 0.74, 0.32, 0.16, '#ffffff', MAT.SMOOTH);       // Fluffy white Border Collie chest ruff!
        pp(0, -0.04, 0.70, 0.16, 0.12, 0.10, '#111111', MAT.SMOOTH);       // Shiny black puppy nose
        pp(0, -0.24, 0.64, 0.14, 0.12, 0.08, '#ff6b81', MAT.SMOOTH);       // Happy pink tongue!
        // Perky semi-folded Border Collie black ears!
        pp(-0.44, 0.56, 0.08, 0.26, 0.44, 0.24, '#181a1f', MAT.SMOOTH, 0.15, 0.28);
        pp( 0.44, 0.56, 0.08, 0.26, 0.44, 0.24, '#181a1f', MAT.SMOOTH, 0.15, -0.28);
        // Happy wagging black tail with classic white tip!
        const wag = Math.sin(this.time * 14) * 0.45;
        pp(0, 0.06, -0.66, 0.20, 0.22, 0.48, '#181a1f', MAT.SMOOTH, 0.45, wag);
        pp(0, 0.22, -0.92, 0.22, 0.24, 0.24, '#ffffff', MAT.SMOOTH, 0.45, wag);
        // Hero red collar + gold tag + celestial wings + golden crown!
        pp(0, -0.36, 0, 1.06, 0.16, 1.06, '#ff3838', MAT.NEON);
        pp(0, -0.38, 0.56, 0.22, 0.22, 0.10, '#ffd740', MAT.NEON);
        pp(-0.98, 0.12, -0.12, 0.92, 0.42, 0.12, '#ffffff', MAT.NEON, 0.1, 0.32 + flap);
        pp( 0.98, 0.12, -0.12, 0.92, 0.42, 0.12, '#ffffff', MAT.NEON, 0.1, -0.32 - flap);
        pp(0, 0.66, 0, 0.64, 0.28, 0.64, '#ffd740', MAT.NEON);
        e.cyl(x, y + 1.25, z, 0.78, 0.08, '#00f5ff', MAT.NEON, 0.92, 0.1, this.time * 2.8, 0);
      } else if (pet.style === 'icon_guardian' || pet.style === 'icon_supreme') {
        // 💠 ICON RARITY PETS: 6 Giant Angel/Royal Wings + Floating Diamond ICON Emblem + 3 Interlocking Rings + Orbiting Stars!
        const isSup = pet.style === 'icon_supreme';
        const wMat = isSup ? MAT.RAINBOW : MAT.NEON;
        const wCol = isSup ? '#ffffff' : '#00f5ff';
        // 6 Flapping Celestial Wings
        for (const [wy, wl, baseR] of [[0.42, 1.35, 0.48], [0.05, 1.15, 0.18], [-0.30, 0.92, -0.10]]) {
          pp(-1.12, wy, -0.16, wl, 0.38, 0.12, wCol, wMat, 0.1, baseR + flap);
          pp( 1.12, wy, -0.16, wl, 0.38, 0.12, wCol, wMat, 0.1, -baseR - flap);
        }
        // Glowing Diamond ICON Chest Emblem & Floating ICON Crown!
        pp(0, 0.0, 0.56, 0.52, 0.52, 0.14, '#ffd740', MAT.NEON, 0, 0.785);
        pp(0, 0.82, 0, 0.92, 0.34, 0.92, '#ffd740', MAT.METAL);
        pp(0, 1.25 + Math.sin(this.time * 5) * 0.08, 0, 0.48, 0.48, 0.48, isSup ? '#ffffff' : '#00f5ff', isSup ? MAT.RAINBOW : MAT.NEON, 0, 0.785);
        // 3 Interlocking Holographic Rings!
        e.cyl(x, y, z, 1.75, 0.09, '#00f5ff', MAT.NEON, 0.92, 0.52, this.time * 2.6, 0);
        e.cyl(x, y, z, 1.75, 0.09, '#ffd740', MAT.NEON, 0.92, -0.52, -this.time * 2.6, 0);
        e.cyl(x, y + 1.55, z, 1.15, 0.09, '#ffffff', MAT.NEON, 0.95, 0.08, this.time * 3.5, 0);
        const orbCount = isSup ? 10 : 8;
        for (let k = 0; k < orbCount; k++) {
          const a = this.time * 3.6 + (k / orbCount) * Math.PI * 2;
          const oCol = isSup ? (k % 3 === 0 ? '#ffd740' : (k % 3 === 1 ? '#00f5ff' : '#ff4df0')) : (k % 2 === 0 ? '#00f5ff' : '#ffd740');
          e.box(x + Math.cos(a) * 1.9, y + Math.sin(this.time * 5 + k) * 0.5, z + Math.sin(a) * 1.9, 0.26, 0.26, 0.26, oCol, MAT.NEON, 1, a, a, 0.785);
        }
      } else if (pet.style === 'pet_goat') {
        // 🐐 PET GOAT (Cabra Suprema): Snout, Goatee Beard, Curved Gold Ram Horns, Neck Bell, 4 Gold Wings & Orbiting Bells!
        pp(0, -0.10, 0.56, 0.52, 0.36, 0.36, '#ffffff', MAT.SMOOTH);             // Cute Goat Snout
        pp(0, -0.36, 0.56, 0.26, 0.34, 0.24, '#e2e8f0', MAT.SMOOTH);             // Cute Goat Goatee Beard!
        pp(-0.56, 0.14, 0.08, 0.34, 0.16, 0.22, '#e2e8f0', MAT.SMOOTH, 0, 0.25); // Floppy Left Ear
        pp( 0.56, 0.14, 0.08, 0.34, 0.16, 0.22, '#e2e8f0', MAT.SMOOTH, 0, -0.25);// Floppy Right Ear
        // Curved Golden Ram Horns!
        pp(-0.38, 0.68, -0.14, 0.20, 0.72, 0.22, '#ffd740', MAT.METAL, -0.5, 0.30);
        pp( 0.38, 0.68, -0.14, 0.20, 0.72, 0.22, '#ffd740', MAT.METAL, -0.5, -0.30);
        // Red Collar + Swinging Gold Bell + Wagging Goat Tail!
        pp(0, -0.38, 0, 1.06, 0.16, 1.06, '#ff3838', MAT.NEON);
        pp(0, -0.48, 0.58, 0.28, 0.34, 0.26, '#ffd740', MAT.METAL, Math.sin(this.time * 12) * 0.3);
        pp(0, 0.08, -0.62, 0.22, 0.24, 0.36, '#ffffff', MAT.SMOOTH, 0.4, Math.sin(this.time * 14) * 0.4);
        // 4 Flapping Golden Angel Wings + Golden GOAT Crown!
        pp(-1.08, 0.26, -0.16, 1.25, 0.42, 0.12, '#ffd740', MAT.NEON, 0.1, 0.42 + flap);
        pp( 1.08, 0.26, -0.16, 1.25, 0.42, 0.12, '#ffd740', MAT.NEON, 0.1, -0.42 - flap);
        pp(-0.92, -0.16, -0.18, 0.95, 0.32, 0.12, '#ffffff', MAT.NEON, 0.1, 0.18 - flap * 0.5);
        pp( 0.92, -0.16, -0.18, 0.95, 0.32, 0.12, '#ffffff', MAT.NEON, 0.1, -0.18 + flap * 0.5);
        pp(0, 0.72, 0.06, 0.70, 0.32, 0.70, '#ffd740', MAT.NEON);
        for (let g = 0; g < 8; g++) {
          const a = this.time * 3.8 + (g / 8) * Math.PI * 2;
          e.box(x + Math.cos(a) * 1.95, y + Math.sin(this.time * 5 + g) * 0.5, z + Math.sin(a) * 1.95, 0.28, 0.32, 0.28, g % 2 === 0 ? '#ffd740' : '#ffffff', MAT.NEON, 1, a, a, 0);
        }
      } else if (pet.style === 'pet_hyper_beast' || pet.style === 'pet_hyper_god') {
        // ⚡ PETS HIPER: 6 Hyper-Electric Wings + 3 Spinning Hyper-Rings + Floating Star Crown + 12 Hyper-Orbs!
        const isGod = pet.style === 'pet_hyper_god';
        for (const [wy, wl, baseR, col, mat] of [
          [0.44, 1.45, 0.50, '#ff00ff', isGod ? MAT.RAINBOW : MAT.NEON],
          [0.04, 1.25, 0.20, '#00f5ff', MAT.NEON],
          [-0.32, 1.0, -0.10, '#ffd740', MAT.NEON]
        ]) {
          pp(-1.18, wy, -0.16, wl, 0.38, 0.12, col, mat, 0.1, baseR + flap);
          pp( 1.18, wy, -0.16, wl, 0.38, 0.12, col, mat, 0.1, -baseR - flap);
        }
        pp(0, 0.04, 0.56, 0.58, 0.58, 0.14, '#ffffff', MAT.RAINBOW, 0, this.time * 4);
        pp(0, 0.84, 0, 0.96, 0.36, 0.96, '#ff00ff', MAT.NEON);
        pp(0, 1.32 + Math.sin(this.time * 6) * 0.10, 0, 0.54, 0.54, 0.54, '#ffffff', MAT.RAINBOW, 0, this.time * 5);
        e.cyl(x, y, z, 1.95, 0.10, '#ff00ff', MAT.NEON, 0.94, 0.55, this.time * 3.8, 0);
        e.cyl(x, y, z, 1.95, 0.10, '#00f5ff', MAT.NEON, 0.94, -0.55, -this.time * 3.8, 0);
        e.cyl(x, y, z, 2.15, 0.08, '#ffd740', MAT.NEON, 0.9, 0.08, this.time * 4.5, 0);
        const hCount = isGod ? 12 : 10;
        for (let k = 0; k < hCount; k++) {
          const a = this.time * 4.4 + (k / hCount) * Math.PI * 2;
          const hCol = k % 3 === 0 ? '#ff00ff' : (k % 3 === 1 ? '#00f5ff' : '#ffd740');
          e.box(x + Math.cos(a) * 2.15, y + Math.sin(this.time * 6 + k) * 0.6, z + Math.sin(a) * 2.15, 0.28, 0.38, 0.28, hCol, MAT.NEON, 1, a, a, 0.785);
        }
      } else if (pet.style === 'pet_maldini' || pet.style === 'pet_zidane') {
        // ⚽ FOOTBALL ICON LEGENDS: Maldini (#3 AC Milan Rossoneri) & Zidane (#10 Royal White/Gold Maestro) + Orbiting 3D Soccer Ball!
        const isMaldini = pet.style === 'pet_maldini';
        if (isMaldini) {
          // AC Milan Black Vertical Stripes + Captain's Gold Armband + Iconic Long Dark Italian Hair!
          pp(-0.28, -0.04, 0.02, 0.18, 0.94, 1.00, '#111111', MAT.SMOOTH);
          pp( 0.28, -0.04, 0.02, 0.18, 0.94, 1.00, '#111111', MAT.SMOOTH);
          pp(0, 0.56, -0.04, 1.02, 0.28, 1.02, '#1e1612', MAT.SMOOTH);      // Top Dark Hair
          pp(0, 0.16, -0.52, 0.98, 0.78, 0.20, '#1e1612', MAT.SMOOTH);      // Iconic Long Back Hair
          pp(-0.56, 0.0, 0, 0.16, 0.28, 0.34, '#ffd740', MAT.NEON);         // Captain Armband!
        } else {
          // Zidane Royal White & Gold Kit + France Blue Trim + Golden Ballon d'Or Crown!
          pp(0, -0.08, 0.49, 0.72, 0.20, 0.08, '#ffd740', MAT.METAL);       // Gold #10 Trim
          pp(-0.52, 0.0, 0, 0.14, 0.88, 0.32, '#1565c0', MAT.SMOOTH);       // Royal Blue Stripe Left
          pp( 0.52, 0.0, 0, 0.14, 0.88, 0.32, '#1565c0', MAT.SMOOTH);       // Royal Blue Stripe Right
          pp(0, 0.52, 0, 0.82, 0.18, 0.82, '#f4c7a1', MAT.SMOOTH);          // Iconic Zidane Head Top
        }
        // Golden Football ICON Crown + Cyan ICON Wings + Orbiting 3D Soccer Ball!
        pp(0, 0.82, 0, 0.78, 0.30, 0.78, '#ffd740', MAT.NEON);
        pp(-1.05, 0.18, -0.14, 1.15, 0.36, 0.12, '#00f5ff', MAT.NEON, 0.1, 0.38 + flap);
        pp( 1.05, 0.18, -0.14, 1.15, 0.36, 0.12, '#00f5ff', MAT.NEON, 0.1, -0.38 - flap);
        e.cyl(x, y - 0.1, z, 1.72, 0.08, '#00f5ff', MAT.NEON, 0.9, 0.4, this.time * 3.0, 0);
        // Spinning 3D Soccer Ball (White + Black patches) orbiting around the Legend!
        const ba = this.time * 4.5;
        const bx = x + Math.cos(ba) * 1.95;
        const by = y + Math.sin(this.time * 6) * 0.45;
        const bz = z + Math.sin(ba) * 1.95;
        e.box(bx, by, bz, 0.52, 0.52, 0.52, isMaldini ? '#ffffff' : '#ffd740', isMaldini ? MAT.SMOOTH : MAT.NEON, 1, ba * 2, ba * 3, 0);
        e.box(bx, by, bz, 0.56, 0.22, 0.22, '#111111', MAT.SMOOTH, 1, ba * 2, ba * 3, 0);
      } else if (pet.style === 'pet_adm_bot' || pet.style === 'pet_adm_owner') {
        // 🛡️ PETS ADM: 6 Matrix/Gold/Crimson Admin Wings + Floating Mini BAN HAMMER + Triple ADM Rings + 14 Code Cubes!
        const isOwner = pet.style === 'pet_adm_owner';
        for (const [wy, wl, baseR, col, mat] of [
          [0.46, 1.55, 0.52, '#00ff66', isOwner ? MAT.RAINBOW : MAT.NEON],
          [0.05, 1.32, 0.22, '#ffd740', MAT.NEON],
          [-0.34, 1.06, -0.10, '#ff1744', MAT.NEON]
        ]) {
          pp(-1.22, wy, -0.16, wl, 0.40, 0.12, col, mat, 0.1, baseR + flap);
          pp( 1.22, wy, -0.16, wl, 0.40, 0.12, col, mat, 0.1, -baseR - flap);
        }
        // Admin Shield Emblem + Royal Crown + Floating Mini BAN HAMMER on top!
        pp(0, 0.04, 0.56, 0.62, 0.52, 0.14, '#00ff66', MAT.NEON);
        pp(0, 0.84, 0, 0.98, 0.36, 0.98, '#ffd740', MAT.METAL);
        const hFloat = 1.42 + Math.sin(this.time * 6.5) * 0.12;
        pp(0, hFloat, 0, 0.18, 0.78, 0.18, '#ffd740', MAT.METAL, 0, this.time * 4);
        pp(0, hFloat + 0.34, 0, 0.76, 0.36, 0.38, '#ff1744', MAT.NEON, 0, this.time * 4);
        e.cyl(x, y, z, 2.05, 0.10, '#00ff66', MAT.NEON, 0.95, 0.55, this.time * 4.0, 0);
        e.cyl(x, y, z, 2.05, 0.10, '#ffd740', MAT.NEON, 0.95, -0.55, -this.time * 4.0, 0);
        e.cyl(x, y, z, 2.25, 0.08, '#ff1744', MAT.NEON, 0.9, 0.08, this.time * 4.8, 0);
        const aCount = isOwner ? 14 : 10;
        for (let k = 0; k < aCount; k++) {
          const a = this.time * 4.6 + (k / aCount) * Math.PI * 2;
          const aCol = k % 3 === 0 ? '#00ff66' : (k % 3 === 1 ? '#ffd740' : '#ff1744');
          e.box(x + Math.cos(a) * 2.25, y + Math.sin(this.time * 6 + k) * 0.65, z + Math.sin(a) * 2.25, 0.30, 0.30, 0.30, aCol, MAT.NEON, 1, a, a, 0.785);
        }
      } else if (pet.style === 'pet_cr7') {
        // ⚽👑 PET CRISTIANO RONALDO (CR7): Portugal Red/Green/Gold #7 Kit, Spiky Hair, 4 Champion Wings & 5 Orbiting Golden Ballons d'Or!
        pp(0, -0.32, 0.02, 1.00, 0.28, 1.00, '#00a846', MAT.SMOOTH);       // Portugal Green Strip
        pp(0, 0.58, -0.02, 1.00, 0.28, 0.98, '#1a120e', MAT.SMOOTH);       // Spiky CR7 Hair
        pp(0, 0.72, 0.22, 0.72, 0.20, 0.36, '#1a120e', MAT.SMOOTH, -0.25); // Front Hair Spike
        pp(0, 0.02, 0.52, 0.42, 0.12, 0.08, '#ffd740', MAT.NEON);          // Gold #7 Top
        pp(0.10, -0.14, 0.52, 0.12, 0.36, 0.08, '#ffd740', MAT.NEON, 0, -0.32);
        pp(0, 0.98, 0, 0.86, 0.34, 0.86, '#ffd740', MAT.NEON);             // Ballon d'Or Crown!
        pp(-1.18, 0.30, -0.16, 1.38, 0.40, 0.12, '#ffd740', MAT.NEON, 0.1, 0.44 + flap);
        pp( 1.18, 0.30, -0.16, 1.38, 0.40, 0.12, '#ffd740', MAT.NEON, 0.1, -0.44 - flap);
        pp(-1.02, -0.18, -0.18, 1.10, 0.34, 0.12, '#d50000', MAT.NEON, 0.1, 0.18 - flap * 0.5);
        pp( 1.02, -0.18, -0.18, 1.10, 0.34, 0.12, '#d50000', MAT.NEON, 0.1, -0.18 + flap * 0.5);
        e.cyl(x, y, z, 2.05, 0.10, '#ffd740', MAT.NEON, 0.95, 0.45, this.time * 3.8, 0);
        // 5 Spinning Golden Ballons d'Or Soccer Balls orbiting CR7!
        for (let b = 0; b < 5; b++) {
          const a = this.time * 4.2 + (b / 5) * Math.PI * 2;
          const bx = x + Math.cos(a) * 2.25;
          const by = y + Math.sin(this.time * 6 + b * 1.2) * 0.65;
          const bz = z + Math.sin(a) * 2.25;
          e.box(bx, by, bz, 0.44, 0.44, 0.44, '#ffd740', MAT.NEON, 1, a * 2, a * 3, 0);
          e.box(bx, by, bz, 0.48, 0.18, 0.18, '#111111', MAT.SMOOTH, 1, a * 2, a * 3, 0);
        }
      }
    }

    _drawParticlesAndLasers(e) {
      for (const pt of this.particles) {
        const s = pt.size * Math.max(0.2, pt.life / pt.maxLife);
        e.box(pt.x, pt.y, pt.z, s, s, s, pt.color, MAT.NEON, 1, this.time * 5, this.time * 4, 0, false);
      }
      for (const l of this.lasers) {
        e.beam(l.x1, l.y1, l.z1, l.x2, l.y2, l.z2, l.thickness, l.color, l.life / l.maxLife);
      }
    }

    // =========================================================================
    // 3D-PROJECTED WORLD LABELS (Pads, Cash Collector, Base Sign, Enemy HP)
    // =========================================================================
    _updateWorldLabels() {
      const activeIds = new Set();

      const setLabel = (id, x, y, z, className, html, maxDist = 52) => {
        const proj = this.engine.projectToScreen(x, y, z);
        if (!proj.visible || proj.depth > maxDist) return;
        activeIds.add(id);
        let el = this.labelNodes.get(id);
        if (!el) {
          el = document.createElement('div');
          this.overlay.appendChild(el);
          this.labelNodes.set(id, el);
        }
        if (el.className !== className) el.className = className;
        if (el._lastHtml !== html) {
          el.innerHTML = html;
          el._lastHtml = html;
        }
        el.style.left = proj.x.toFixed(1) + 'px';
        el.style.top = proj.y.toFixed(1) + 'px';
        const sc = clamp(18 / proj.depth, 0.62, 1.05);
        el.style.transform = `translate(-50%, -100%) scale(${sc.toFixed(2)})`;
      };

      // Base Sign
      if (this.state.unlocked.floor_walls_1) {
        setLabel('base_sign', 0, 7.6, 13.8, 'world-label sign', '⚡ MEGA TYCOON 3D ⚡', 65);
      }

      // Cash Collector Label
      if (this.state.unlocked.starter_dropper) {
        const amt = formatMoney(this.state.pendingCash);
        const autoTag = this.state.unlocked.auto_collect ? ' (AUTO)' : ' — Pise aqui!';
        setLabel(
          'cash_collector',
          -1.8, 3.0, 6.8,
          'world-label collector',
          `💰 COFRE${autoTag}<span class="price-tag">${amt}</span>`,
          48
        );
      }

      // Jump Pad Labels
      if (this.state.unlocked.second_floor) {
        setLabel('jp1', 2.2, 1.8, -8.5, 'world-label sign', '⬆️ Elevador 2º Andar', 36);
      }
      if (this.state.unlocked.roof_helipad) {
        setLabel('jp2', 9.4, 8.8, -9.2, 'world-label sign', '🚁 Elevador Terraço', 36);
      }

      // Obby Sign with Live Clock & Record + Treasure Chest Respawn Countdown!
      const nowOb = new Date();
      const obTimeStr = `${String(nowOb.getHours()).padStart(2, '0')}:${String(nowOb.getMinutes()).padStart(2, '0')}:${String(nowOb.getSeconds()).padStart(2, '0')}`;
      const recStr = this.state.bestObbyTime ? ` • 🏆 ${this.state.bestObbyTime.toFixed(1)}s` : '';
      setLabel('obby_sign', 18.0, 3.4, 9.5, 'world-label sign', `🌈 MINI-OBBY 🕒 ${obTimeStr}<span class="price-tag">⏱️ Corrida${recStr}</span>`, 52);

      const topOb = this.obbies[this.obbies.length - 1];
      if (topOb) {
        if (topOb.collected) {
          const remS = Math.max(1, Math.ceil(topOb.respawnTimer));
          const rm = String(Math.floor(remS / 60)).padStart(2, '0');
          const rs = String(remS % 60).padStart(2, '0');
          setLabel('obby_chest_timer', topOb.x, topOb.y + 2.8, topOb.z, 'world-label locked', `⏳ Novo Baú em<span class="price-tag">${rm}:${rs}</span>`, 55);
        } else {
          setLabel('obby_chest_timer', topOb.x, topOb.y + 3.0, topOb.z, 'world-label collector', '🎁 BAÚ DO OBBY<span class="price-tag">Chegue p/ parar o relógio!</span>', 55);
        }
      }

      // Purple Knight Castle & Morph Pad Signs
      setLabel(
        'castle_sign',
        -30, 10.6, 8.2,
        'world-label sign',
        this.state.unlocked.knight_castle ? '👑 CASTELO DO CAVALEIRO (SEU!)' : '🏰 CASTELO DO CAVALEIRO ROXO',
        68
      );
      setLabel('knight_morph', -33.5, 2.5, 11.0, 'world-label collector', '⚔️ Virar Cavaleiro Roxo<span class="price-tag">GRÁTIS!</span>', 46);

      // Secret Rocky Cave Signs
      setLabel('cave_sign', -48, 11.2, 8.2, 'world-label sign', '🪨 CAVERNA SECRETA DAS ARMAS', 72);
      setLabel('cave_altar', -48, 3.0, 6.2, 'world-label collector', '⚔️ 9 Armas Raras<span class="price-tag">Pise p/ Abrir!</span>', 34);
      setLabel('cave_secret_boss', -48, 3.2, -0.8, 'world-label locked', '👁️ PORTAL SECRETO<span class="price-tag">Invocar Boss Secreto!</span>', 34);
      if (this.caveChestCooldown <= 0) {
        setLabel('cave_chest', -48, 2.6, 1.5, 'world-label affordable', '🎁 Baú da Caverna<span class="price-tag">+$ + 5% Arma!</span>', 28);
      }

      // 3D Egg Hatcher Station Sign
      {
        const tN = this._towerFloorsBuilt();
        for (let k = 1; k <= tN; k++) {
          setLabel('tower_floor_' + k, -4.6, this._towerFloorY(k) + 5.6, -21.6, 'world-label collector',
            k === 7 ? '👑 7º ANDAR<span class="price-tag">Cobertura VIP</span>' : `🏙️ ${k === 1 ? 'TÉRREO' : k + 'º ANDAR'}`, 70);
        }
        if (tN >= 2) setLabel('tower_elev', 5.3, 3.2, -23.6, 'world-label collector', '🛗 ELEVADOR<span class="price-tag">Pise para subir!</span>', 30);
      }
      setLabel('egg_station', 0, 3.6, 28.2, 'world-label collector', '🥚 OVOS & PETS<span class="price-tag">🛡️ ADM • ⚽ OVO CR7!</span>', 46);

      // Neighborhood House Signs
      for (const h of window.NEIGHBORHOOD_HOUSES) {
        const owned = h.ownerItem && !!this.state.unlocked[h.ownerItem];
        const txt = owned ? `${h.name} ⭐ SUA!` : h.name;
        setLabel('house_' + h.id, h.x, h.h + 2.6, h.z, 'world-label sign', txt, 55);
      }

      // Available Tycoon Pads
      for (const item of window.TYCOON_ITEMS) {
        if (!this.isItemAvailable(item)) continue;
        const canBuy = this.state.cash >= item.cost;
        const priceStr = item.cost === 0 ? 'GRÁTIS!' : formatMoney(item.cost);
        setLabel(
          'pad_' + item.id,
          item.pad[0], item.pad[1] + 1.5, item.pad[2],
          'world-label ' + (canBuy ? 'affordable' : 'locked'),
          `${item.icon} ${item.name}<span class="price-tag">${priceStr}</span>`,
          44
        );
      }

      // Enemy HP Bars (Final Boss uses the big top Boss Health Bar instead!)
      for (const bot of this.enemies) {
        if (bot.isFinalBoss) continue;
        const pct = Math.max(0, Math.round((bot.hp / bot.maxHp) * 100));
        setLabel(
          bot.id,
          bot.x, bot.y + 3.6 * bot.scale, bot.z,
          'enemy-hp-bar',
          `<div class="enemy-hp-fill" style="width:${pct}%"></div>`,
          58
        );
      }

      // Remote Multiplayer Nametags & Floating Roblox Speech Bubbles!
      if (this.mp && this.mp.connected) {
        const now = performance.now();
        if (this.myChatBubble && now < this.myChatUntil) {
          setLabel('my_chat', this.player.x, this.player.y + 4.4, this.player.z, 'world-label chat-bubble', '💬 ' + this.myChatBubble.replace(/</g, '&lt;'), 55);
        }
        for (const peer of this.mp.peers.values()) {
          const safeName = (peer.name || 'Amigo').replace(/</g, '&lt;');
          const crown = peer.rebirths > 0 ? '👑 ' : '🟢 ';
          setLabel('peer_tag_' + peer.id, peer.x, peer.y + 3.9, peer.z, 'world-label player-tag', crown + safeName, 75);
          if (peer.chatBubble) {
            const safeMsg = peer.chatBubble.replace(/</g, '&lt;');
            setLabel('peer_chat_' + peer.id, peer.x, peer.y + 5.0, peer.z, 'world-label chat-bubble', '💬 ' + safeMsg, 60);
          }
        }
      }

      // Prune hidden/removed labels
      for (const [id, el] of this.labelNodes.entries()) {
        if (!activeIds.has(id)) {
          el.remove();
          this.labelNodes.delete(id);
        }
      }
    }
  }

  window.addEventListener('DOMContentLoaded', () => {
    window.game = new MegaTycoonGame();
  });
})();
