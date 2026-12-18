// Procedural Web Audio API Sound Effects (100% offline, zero external files)
(function () {
  class SoundFX {
    constructor() {
      this.ctx = null;
      this.muted = false;
      this.lastUpgradeTime = 0;
      this.lastErrorTime = 0;
    }

    ensure() {
      if (this.muted) return null;
      if (!this.ctx) {
        const AudioCtx = window.AudioContext || window.webkitAudioContext;
        if (!AudioCtx) return null;
        this.ctx = new AudioCtx();
      }
      if (this.ctx.state === 'suspended') {
        this.ctx.resume().catch(() => {});
      }
      return this.ctx;
    }

    toggleMute() {
      this.muted = !this.muted;
      return this.muted;
    }

    tone(freq, dur, type = 'sine', vol = 0.14, delay = 0, endFreq = null) {
      const ctx = this.ensure();
      if (!ctx) return;
      const now = ctx.currentTime + delay;
      const osc = ctx.createOscillator();
      const gain = ctx.createGain();
      osc.type = type;
      osc.frequency.setValueAtTime(freq, now);
      if (endFreq !== null) {
        osc.frequency.exponentialRampToValueAtTime(Math.max(20, endFreq), now + dur);
      }
      gain.gain.setValueAtTime(0.001, now);
      gain.gain.linearRampToValueAtTime(vol, now + 0.015);
      gain.gain.exponentialRampToValueAtTime(0.0008, now + dur);
      osc.connect(gain);
      gain.connect(ctx.destination);
      osc.start(now);
      osc.stop(now + dur + 0.02);
    }

    playCash() {
      this.tone(880, 0.11, 'triangle', 0.18, 0);
      this.tone(1318.5, 0.18, 'triangle', 0.2, 0.075);
      this.tone(1760, 0.22, 'sine', 0.14, 0.14);
    }

    playCoin() {
      this.tone(1046.5, 0.09, 'sine', 0.15, 0);
      this.tone(1568, 0.16, 'triangle', 0.16, 0.065);
    }

    playBuy() {
      this.tone(523.25, 0.12, 'triangle', 0.18, 0);
      this.tone(659.25, 0.12, 'triangle', 0.18, 0.07);
      this.tone(783.99, 0.14, 'triangle', 0.19, 0.14);
      this.tone(1046.5, 0.26, 'sine', 0.22, 0.21);
    }

    playError() {
      const now = performance.now();
      if (now - this.lastErrorTime < 550) return;
      this.lastErrorTime = now;
      this.tone(185, 0.14, 'sawtooth', 0.1, 0, 130);
    }

    playJump(superJump = false) {
      if (superJump) {
        this.tone(260, 0.22, 'sine', 0.16, 0, 780);
      } else {
        this.tone(240, 0.13, 'sine', 0.13, 0, 520);
      }
    }

    playBounce() {
      this.tone(300, 0.24, 'triangle', 0.18, 0, 960);
    }

    playLaser(pitch = 1) {
      this.tone(920 * pitch, 0.11, 'sawtooth', 0.08, 0, 220 * pitch);
    }

    playUpgrade() {
      const now = performance.now();
      if (now - this.lastUpgradeTime < 180) return;
      this.lastUpgradeTime = now;
      this.tone(660, 0.08, 'sine', 0.06, 0, 1180);
    }

    playEnemyDefeat() {
      this.tone(440, 0.08, 'square', 0.09, 0, 220);
      this.tone(880, 0.12, 'triangle', 0.14, 0.06, 1320);
    }

    playRebirth() {
      const notes = [523.25, 659.25, 783.99, 1046.5, 1318.5, 1568];
      notes.forEach((n, i) => {
        this.tone(n, 0.28, 'triangle', 0.18, i * 0.085);
      });
    }

    playBossSpawn() {
      this.tone(110, 0.55, 'sawtooth', 0.16, 0, 82);
      this.tone(164.8, 0.5, 'sawtooth', 0.12, 0.08, 123.5);
      this.tone(73.4, 0.85, 'triangle', 0.22, 0.18, 55);
    }

    playBossSlam() {
      this.tone(150, 0.42, 'sawtooth', 0.2, 0, 38);
      this.tone(90, 0.5, 'triangle', 0.22, 0.04, 30);
    }

    playBossMeteor() {
      this.tone(640, 0.24, 'sine', 0.11, 0, 140);
      this.tone(120, 0.34, 'sawtooth', 0.16, 0.18, 42);
    }

    playBossShield() {
      this.tone(330, 0.22, 'triangle', 0.14, 0, 660);
      this.tone(495, 0.3, 'sine', 0.14, 0.08, 880);
    }

    playBossSummon() {
      this.tone(220, 0.2, 'sawtooth', 0.11, 0, 440);
      this.tone(277, 0.25, 'sawtooth', 0.11, 0.1, 554);
      this.tone(330, 0.3, 'triangle', 0.14, 0.2, 660);
    }

    playGoat() {
      // Playful warbling "BÉÉÉ!" goat bleat sound!
      const ctx = this.ensure();
      if (!ctx) return;
      const now = ctx.currentTime;
      const osc = ctx.createOscillator();
      const lfo = ctx.createOscillator();
      const lfoGain = ctx.createGain();
      const gain = ctx.createGain();
      osc.type = 'sawtooth';
      osc.frequency.setValueAtTime(340, now);
      osc.frequency.linearRampToValueAtTime(295, now + 0.26);
      lfo.type = 'sine';
      lfo.frequency.setValueAtTime(26, now);
      lfoGain.gain.setValueAtTime(36, now);
      lfo.connect(lfoGain);
      lfoGain.connect(osc.frequency);
      gain.gain.setValueAtTime(0.001, now);
      gain.gain.linearRampToValueAtTime(0.11, now + 0.02);
      gain.gain.exponentialRampToValueAtTime(0.001, now + 0.28);
      osc.connect(gain);
      gain.connect(ctx.destination);
      osc.start(now);
      lfo.start(now);
      osc.stop(now + 0.3);
      lfo.stop(now + 0.3);
    }

    playSiuuu() {
      // Triumphant stadium fanfare & rising "SIIIUUU!!" chord!
      this.tone(440, 0.14, 'triangle', 0.13, 0, 587);
      this.tone(587, 0.22, 'sawtooth', 0.10, 0.08, 880);
      this.tone(880, 0.36, 'triangle', 0.14, 0.16, 1175);
      this.tone(659, 0.34, 'sine', 0.12, 0.18, 988);
    }
  }

  window.SoundFX = new SoundFX();
})();
