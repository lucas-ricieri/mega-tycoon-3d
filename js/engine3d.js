// Custom Zero-Dependency WebGL 3D Roblox-Style Brick Engine
// Supports procedural Roblox studs, animated conveyor belts, neon glow, rainbow shimmer,
// real-time WebGL2 PCF shadow mapping (with safe fallback), and 3D-to-2D label projection.
(function () {
  const MAT = {
    STUD: 0,
    SMOOTH: 1,
    CONVEYOR: 2,
    NEON: 3,
    GLASS: 4,
    METAL: 5,
    RAINBOW: 6,
    GRASS: 7
  };

  // --- Matrix & Vector Math (Column-Major Float32Array) ---
  const Mat4 = {
    create() {
      const m = new Float32Array(16);
      m[0] = m[5] = m[10] = m[15] = 1;
      return m;
    },
    multiply(out, a, b) {
      const a00 = a[0], a01 = a[1], a02 = a[2], a03 = a[3];
      const a10 = a[4], a11 = a[5], a12 = a[6], a13 = a[7];
      const a20 = a[8], a21 = a[9], a22 = a[10], a23 = a[11];
      const a30 = a[12], a31 = a[13], a32 = a[14], a33 = a[15];

      for (let i = 0; i < 4; i++) {
        const b0 = b[i * 4], b1 = b[i * 4 + 1], b2 = b[i * 4 + 2], b3 = b[i * 4 + 3];
        out[i * 4]     = b0 * a00 + b1 * a10 + b2 * a20 + b3 * a30;
        out[i * 4 + 1] = b0 * a01 + b1 * a11 + b2 * a21 + b3 * a31;
        out[i * 4 + 2] = b0 * a02 + b1 * a12 + b2 * a22 + b3 * a32;
        out[i * 4 + 3] = b0 * a03 + b1 * a13 + b2 * a23 + b3 * a33;
      }
      return out;
    },
    perspective(out, fovy, aspect, near, far) {
      const f = 1.0 / Math.tan(fovy / 2);
      const nf = 1 / (near - far);
      out.fill(0);
      out[0] = f / aspect;
      out[5] = f;
      out[10] = (far + near) * nf;
      out[11] = -1;
      out[14] = 2 * far * near * nf;
      return out;
    },
    ortho(out, left, right, bottom, top, near, far) {
      const lr = 1 / (left - right);
      const bt = 1 / (bottom - top);
      const nf = 1 / (near - far);
      out.fill(0);
      out[0] = -2 * lr;
      out[5] = -2 * bt;
      out[10] = 2 * nf;
      out[12] = (left + right) * lr;
      out[13] = (top + bottom) * bt;
      out[14] = (far + near) * nf;
      out[15] = 1;
      return out;
    },
    lookAt(out, eye, center, up) {
      let zx = eye[0] - center[0], zy = eye[1] - center[1], zz = eye[2] - center[2];
      let len = Math.hypot(zx, zy, zz) || 1;
      zx /= len; zy /= len; zz /= len;

      let xx = up[1] * zz - up[2] * zy;
      let xy = up[2] * zx - up[0] * zz;
      let xz = up[0] * zy - up[1] * zx;
      len = Math.hypot(xx, xy, xz) || 1;
      xx /= len; xy /= len; xz /= len;

      const yx = zy * xz - zz * xy;
      const yy = zz * xx - zx * xz;
      const yz = zx * xy - zy * xx;

      out[0] = xx; out[1] = yx; out[2] = zx; out[3] = 0;
      out[4] = xy; out[5] = yy; out[6] = zy; out[7] = 0;
      out[8] = xz; out[9] = yz; out[10] = zz; out[11] = 0;
      out[12] = -(xx * eye[0] + xy * eye[1] + xz * eye[2]);
      out[13] = -(yx * eye[0] + yy * eye[1] + yz * eye[2]);
      out[14] = -(zx * eye[0] + zy * eye[1] + zz * eye[2]);
      out[15] = 1;
      return out;
    },
    // T * Ry * Rx * Rz * S
    composeTRS(out, px, py, pz, rx, ry, rz, sx, sy, sz) {
      const cy = Math.cos(ry), syr = Math.sin(ry);
      const cx = Math.cos(rx), sxr = Math.sin(rx);
      const cz = Math.cos(rz), szr = Math.sin(rz);

      const r00 = cy * cz + syr * sxr * szr;
      const r01 = cx * szr;
      const r02 = -syr * cz + cy * sxr * szr;

      const r10 = -cy * szr + syr * sxr * cz;
      const r11 = cx * cz;
      const r12 = syr * szr + cy * sxr * cz;

      const r20 = syr * cx;
      const r21 = -sxr;
      const r22 = cy * cx;

      out[0] = r00 * sx; out[1] = r01 * sx; out[2] = r02 * sx; out[3] = 0;
      out[4] = r10 * sy; out[5] = r11 * sy; out[6] = r12 * sy; out[7] = 0;
      out[8] = r20 * sz; out[9] = r21 * sz; out[10] = r22 * sz; out[11] = 0;
      out[12] = px;      out[13] = py;      out[14] = pz;      out[15] = 1;
      return out;
    }
  };

  function hexToRgb(hex) {
    if (Array.isArray(hex)) return hex;
    const h = hex.replace('#', '');
    const n = parseInt(h, 16);
    return [((n >> 16) & 255) / 255, ((n >> 8) & 255) / 255, (n & 255) / 255];
  }

  // --- Procedural Geometry Builders ---
  function buildBoxGeometry() {
    // 6 faces * 4 verts, pos(3) + norm(3)
    const faces = [
      // +Y top
      { n: [0, 1, 0], v: [[-0.5, 0.5, 0.5], [0.5, 0.5, 0.5], [0.5, 0.5, -0.5], [-0.5, 0.5, -0.5]] },
      // -Y bottom
      { n: [0, -1, 0], v: [[-0.5, -0.5, -0.5], [0.5, -0.5, -0.5], [0.5, -0.5, 0.5], [-0.5, -0.5, 0.5]] },
      // +Z front
      { n: [0, 0, 1], v: [[-0.5, -0.5, 0.5], [0.5, -0.5, 0.5], [0.5, 0.5, 0.5], [-0.5, 0.5, 0.5]] },
      // -Z back
      { n: [0, 0, -1], v: [[0.5, -0.5, -0.5], [-0.5, -0.5, -0.5], [-0.5, 0.5, -0.5], [0.5, 0.5, -0.5]] },
      // +X right
      { n: [1, 0, 0], v: [[0.5, -0.5, 0.5], [0.5, -0.5, -0.5], [0.5, 0.5, -0.5], [0.5, 0.5, 0.5]] },
      // -X left
      { n: [-1, 0, 0], v: [[-0.5, -0.5, -0.5], [-0.5, -0.5, 0.5], [-0.5, 0.5, 0.5], [-0.5, 0.5, -0.5]] }
    ];
    const verts = [];
    const idx = [];
    let base = 0;
    for (const f of faces) {
      for (const p of f.v) {
        verts.push(p[0], p[1], p[2], f.n[0], f.n[1], f.n[2]);
      }
      idx.push(base, base + 1, base + 2, base, base + 2, base + 3);
      base += 4;
    }
    return { verts: new Float32Array(verts), idx: new Uint16Array(idx) };
  }

  function buildCylinderGeometry(segs = 16) {
    const verts = [];
    const idx = [];
    // Side
    for (let i = 0; i <= segs; i++) {
      const a = (i / segs) * Math.PI * 2;
      const c = Math.cos(a), s = Math.sin(a);
      verts.push(c * 0.5, -0.5, s * 0.5, c, 0, s);
      verts.push(c * 0.5,  0.5, s * 0.5, c, 0, s);
    }
    for (let i = 0; i < segs; i++) {
      const k = i * 2;
      idx.push(k, k + 1, k + 3, k, k + 3, k + 2);
    }
    // Top cap
    const topCenter = verts.length / 6;
    verts.push(0, 0.5, 0, 0, 1, 0);
    for (let i = 0; i <= segs; i++) {
      const a = (i / segs) * Math.PI * 2;
      verts.push(Math.cos(a) * 0.5, 0.5, Math.sin(a) * 0.5, 0, 1, 0);
    }
    for (let i = 0; i < segs; i++) {
      idx.push(topCenter, topCenter + 1 + i + 1, topCenter + 1 + i);
    }
    // Bottom cap
    const botCenter = verts.length / 6;
    verts.push(0, -0.5, 0, 0, -1, 0);
    for (let i = 0; i <= segs; i++) {
      const a = (i / segs) * Math.PI * 2;
      verts.push(Math.cos(a) * 0.5, -0.5, Math.sin(a) * 0.5, 0, -1, 0);
    }
    for (let i = 0; i < segs; i++) {
      idx.push(botCenter, botCenter + 1 + i, botCenter + 1 + i + 1);
    }
    return { verts: new Float32Array(verts), idx: new Uint16Array(idx) };
  }

  function buildConeGeometry(segs = 12) {
    const verts = [];
    const idx = [];
    const slopeY = 0.5 / Math.hypot(0.5, 1.0);
    const slopeR = 1.0 / Math.hypot(0.5, 1.0);
    for (let i = 0; i < segs; i++) {
      const a0 = (i / segs) * Math.PI * 2;
      const a1 = ((i + 1) / segs) * Math.PI * 2;
      const am = (a0 + a1) * 0.5;
      const base = verts.length / 6;
      verts.push(0, 0.5, 0, Math.cos(am) * slopeR, slopeY, Math.sin(am) * slopeR);
      verts.push(Math.cos(a1) * 0.5, -0.5, Math.sin(a1) * 0.5, Math.cos(a1) * slopeR, slopeY, Math.sin(a1) * slopeR);
      verts.push(Math.cos(a0) * 0.5, -0.5, Math.sin(a0) * 0.5, Math.cos(a0) * slopeR, slopeY, Math.sin(a0) * slopeR);
      idx.push(base, base + 1, base + 2);
    }
    const botCenter = verts.length / 6;
    verts.push(0, -0.5, 0, 0, -1, 0);
    for (let i = 0; i <= segs; i++) {
      const a = (i / segs) * Math.PI * 2;
      verts.push(Math.cos(a) * 0.5, -0.5, Math.sin(a) * 0.5, 0, -1, 0);
    }
    for (let i = 0; i < segs; i++) {
      idx.push(botCenter, botCenter + 1 + i, botCenter + 1 + i + 1);
    }
    return { verts: new Float32Array(verts), idx: new Uint16Array(idx) };
  }

  // --- Shaders ---
  const SKY_VS = `
    attribute vec2 aPos;
    varying vec2 vUv;
    void main() {
      vUv = aPos * 0.5 + 0.5;
      gl_Position = vec4(aPos, 0.999, 1.0);
    }
  `;

  const SKY_FS = `
    precision mediump float;
    varying vec2 vUv;
    uniform float uPitch;
    void main() {
      float h = clamp(vUv.y + uPitch * 0.25, 0.0, 1.0);
      vec3 horizon = vec3(0.68, 0.90, 1.0);
      vec3 midSky  = vec3(0.24, 0.64, 0.98);
      vec3 zenith  = vec3(0.10, 0.42, 0.86);
      vec3 col = mix(horizon, midSky, smoothstep(0.0, 0.52, h));
      col = mix(col, zenith, smoothstep(0.45, 1.0, h));
      // Soft sun glow top-right
      float sunD = length(vUv - vec2(0.80, 0.84));
      col += vec3(1.0, 0.95, 0.78) * smoothstep(0.24, 0.0, sunD) * 0.48;
      col += vec3(1.0, 0.98, 0.90) * smoothstep(0.055, 0.025, sunD) * 0.65;
      gl_FragColor = vec4(col, 1.0);
    }
  `;

  const SHADOW_VS = `
    attribute vec3 aPos;
    uniform mat4 uLightVP;
    uniform mat4 uModel;
    void main() {
      gl_Position = uLightVP * uModel * vec4(aPos, 1.0);
    }
  `;

  const SHADOW_FS = `
    precision mediump float;
    void main() {
      gl_FragColor = vec4(1.0);
    }
  `;

  const MAIN_VS = `
    attribute vec3 aPos;
    attribute vec3 aNormal;
    uniform mat4 uVP;
    uniform mat4 uModel;
    uniform mat4 uLightVP;
    uniform vec3 uScale;
    varying vec3 vWorldPos;
    varying vec3 vNormal;
    varying vec3 vLocalPos;
    varying vec3 vLocalScaled;
    varying vec4 vLightSpacePos;

    void main() {
      vec4 world = uModel * vec4(aPos, 1.0);
      vWorldPos = world.xyz;
      // Normal transformed by upper 3x3 with inverse scale compensation
      vec3 invS = vec3(
        uScale.x != 0.0 ? 1.0 / uScale.x : 1.0,
        uScale.y != 0.0 ? 1.0 / uScale.y : 1.0,
        uScale.z != 0.0 ? 1.0 / uScale.z : 1.0
      );
      mat3 rotM = mat3(
        uModel[0].xyz * invS.x,
        uModel[1].xyz * invS.y,
        uModel[2].xyz * invS.z
      );
      vNormal = normalize(rotM * aNormal);
      vLocalPos = aPos;
      vLocalScaled = aPos * uScale;
      vLightSpacePos = uLightVP * world;
      gl_Position = uVP * world;
    }
  `;

  const MAIN_FS = `
    precision highp float;
    varying vec3 vWorldPos;
    varying vec3 vNormal;
    varying vec3 vLocalPos;
    varying vec3 vLocalScaled;
    varying vec4 vLightSpacePos;

    uniform vec3 uColor;
    uniform float uAlpha;
    uniform float uMatType;
    uniform float uTime;
    uniform vec3 uCamPos;
    uniform vec3 uSunDir;
    uniform float uHasShadows;
    uniform sampler2D uShadowMap;
    uniform float uShadowTexel;

    float sampleShadow(vec4 lightPos, float ndl) {
      if (uHasShadows < 0.5) return 1.0;
      vec3 proj = lightPos.xyz / lightPos.w;
      proj = proj * 0.5 + 0.5;
      if (proj.x < 0.02 || proj.x > 0.98 || proj.y < 0.02 || proj.y > 0.98 || proj.z > 0.999) {
        return 1.0;
      }
      float bias = max(0.0022 * (1.0 - ndl), 0.0008);
      float lit = 0.0;
      for (int dx = -1; dx <= 1; dx++) {
        for (int dy = -1; dy <= 1; dy++) {
          vec2 uv = proj.xy + vec2(float(dx), float(dy)) * uShadowTexel;
          float closest = texture2D(uShadowMap, uv).r;
          lit += (proj.z - bias <= closest) ? 1.0 : 0.0;
        }
      }
      return mix(0.46, 1.0, lit / 9.0);
    }

    vec3 hsv2rgb(vec3 c) {
      vec4 K = vec4(1.0, 2.0/3.0, 1.0/3.0, 3.0);
      vec3 p = abs(fract(c.xxx + K.xyz) * 6.0 - K.www);
      return c.z * mix(K.xxx, clamp(p - K.xxx, 0.0, 1.0), c.y);
    }

    void main() {
      vec3 N = normalize(vNormal);
      vec3 L = normalize(uSunDir);
      vec3 V = normalize(uCamPos - vWorldPos);
      vec3 H = normalize(L + V);

      vec3 baseCol = uColor;
      float specPow = 28.0;
      float specStrength = 0.22;
      float emissive = 0.0;
      float alpha = uAlpha;

      // Subtle brick edge bevel on all plastic blocks
      vec3 edgeD = abs(vLocalPos);
      float edgeMask = smoothstep(0.455, 0.498, max(max(edgeD.x, edgeD.y), edgeD.z));

      // MAT 0: Classic Roblox Studded Plastic
      if (uMatType < 0.5) {
        if (N.y > 0.72) {
          vec2 cell = fract(vLocalScaled.xz * 0.95) - 0.5;
          float d = length(cell);
          float studRing = smoothstep(0.32, 0.27, d) - smoothstep(0.24, 0.19, d);
          float studTop  = smoothstep(0.26, 0.21, d);
          float rimShade = smoothstep(0.36, 0.30, d) * (1.0 - studTop);
          baseCol *= (1.0 - rimShade * 0.16);
          baseCol += vec3(0.075) * studTop;
          baseCol += vec3(0.05) * studRing * clamp(dot(normalize(vec2(cell.x, cell.y) + 0.001), vec2(0.6, 0.8)), -1.0, 1.0);
        }
        baseCol *= (1.0 - edgeMask * 0.08);
      }
      // MAT 1: Smooth Plastic
      else if (uMatType < 1.5) {
        specPow = 42.0;
        specStrength = 0.28;
        baseCol *= (1.0 - edgeMask * 0.05);
      }
      // MAT 2: Animated Conveyor Belt
      else if (uMatType < 2.5) {
        if (N.y > 0.7) {
          float beltU = vLocalScaled.x;
          float beltV = vLocalScaled.z - uTime * 3.6;
          float chev = fract(beltV * 0.55 + abs(beltU) * 0.55);
          float arrow = smoothstep(0.18, 0.24, chev) * (1.0 - smoothstep(0.40, 0.46, chev));
          float rail = step(0.42, abs(vLocalPos.x));
          vec3 stripeCol = mix(vec3(0.14, 0.17, 0.22), vec3(0.15, 0.92, 1.0), arrow * (1.0 - rail));
          baseCol = mix(stripeCol, vec3(0.95, 0.78, 0.18), rail);
          emissive = arrow * (1.0 - rail) * 0.55;
        } else {
          baseCol = vec3(0.16, 0.19, 0.25);
        }
      }
      // MAT 3: Neon Glowing Emissive
      else if (uMatType < 3.5) {
        float pulse = 0.92 + 0.12 * sin(uTime * 4.5 + vWorldPos.x * 0.4 + vWorldPos.z * 0.4);
        baseCol *= pulse;
        emissive = 0.82;
        specStrength = 0.15;
      }
      // MAT 4: Translucent Glass / Laser Barrier
      else if (uMatType < 4.5) {
        float scan = 0.5 + 0.5 * sin(vWorldPos.y * 12.0 - uTime * 7.0);
        baseCol += vec3(0.14) * scan;
        emissive = 0.42;
        specPow = 64.0;
        specStrength = 0.55;
      }
      // MAT 5: Shiny Metal / Gold / Copper
      else if (uMatType < 5.5) {
        specPow = 72.0;
        specStrength = 0.72;
        float fresnel = pow(1.0 - max(dot(N, V), 0.0), 3.0);
        baseCol += vec3(0.18, 0.20, 0.24) * fresnel;
      }
      // MAT 6: Shimmering Rainbow Crystal
      else if (uMatType < 6.5) {
        float hue = fract(uTime * 0.28 + (vWorldPos.x + vWorldPos.y + vWorldPos.z) * 0.14);
        baseCol = hsv2rgb(vec3(hue, 0.82, 1.0));
        emissive = 0.48;
        specPow = 64.0;
        specStrength = 0.65;
      }
      // MAT 7: Grass / Roblox Baseplate Studs
      else {
        if (N.y > 0.72) {
          vec2 cell = fract(vWorldPos.xz * 0.55) - 0.5;
          float d = length(cell);
          float studTop = smoothstep(0.24, 0.18, d);
          float patchVar = 0.96 + 0.06 * sin(vWorldPos.x * 0.14) * cos(vWorldPos.z * 0.14);
          baseCol = baseCol * patchVar + vec3(0.045, 0.06, 0.03) * studTop;
        }
        specStrength = 0.06;
      }

      float ndl = max(dot(N, L), 0.0);
      float shadow = (emissive > 0.6) ? 1.0 : sampleShadow(vLightSpacePos, ndl);

      // Hemisphere sky/ground ambient + sunny direct light
      vec3 hemi = mix(vec3(0.32, 0.36, 0.42), vec3(0.62, 0.72, 0.86), N.y * 0.5 + 0.5);
      vec3 direct = vec3(1.0, 0.97, 0.90) * ndl * 0.85 * shadow;
      float spec = pow(max(dot(N, H), 0.0), specPow) * specStrength * shadow * step(0.01, ndl);

      vec3 litColor = baseCol * (hemi * 0.74 + direct) + vec3(spec);
      vec3 finalCol = mix(litColor, baseCol * 1.15, emissive);

      // Crisp bright atmospheric horizon fog
      float dist = length(uCamPos - vWorldPos);
      float fog = smoothstep(85.0, 215.0, dist);
      finalCol = mix(finalCol, vec3(0.62, 0.86, 1.0), fog * 0.85);

      gl_FragColor = vec4(finalCol, alpha);
    }
  `;

  function compileShader(gl, type, src) {
    const sh = gl.createShader(type);
    gl.shaderSource(sh, src);
    gl.compileShader(sh);
    if (!gl.getShaderParameter(sh, gl.COMPILE_STATUS)) {
      console.error('Shader compile error:', gl.getShaderInfoLog(sh));
      return null;
    }
    return sh;
  }

  function createProgram(gl, vsSrc, fsSrc) {
    const vs = compileShader(gl, gl.VERTEX_SHADER, vsSrc);
    const fs = compileShader(gl, gl.FRAGMENT_SHADER, fsSrc);
    const prog = gl.createProgram();
    gl.attachShader(prog, vs);
    gl.attachShader(prog, fs);
    gl.linkProgram(prog);
    if (!gl.getProgramParameter(prog, gl.LINK_STATUS)) {
      console.error('Program link error:', gl.getProgramInfoLog(prog));
      return null;
    }
    return prog;
  }

  class Engine3D {
    constructor(canvas) {
      this.canvas = canvas;
      this.isWebGL2 = false;
      let gl = canvas.getContext('webgl2', { antialias: true, alpha: false, powerPreference: 'high-performance' });
      if (gl) {
        this.isWebGL2 = true;
      } else {
        gl = canvas.getContext('webgl', { antialias: true, alpha: false }) ||
             canvas.getContext('experimental-webgl', { antialias: true, alpha: false });
      }
      if (!gl) {
        throw new Error('WebGL não suportado neste navegador.');
      }
      this.gl = gl;
      this.width = 1;
      this.height = 1;

      this.projMat = Mat4.create();
      this.viewMat = Mat4.create();
      this.vpMat = Mat4.create();
      this.lightProj = Mat4.create();
      this.lightView = Mat4.create();
      this.lightVP = Mat4.create();
      this.modelMat = Mat4.create();

      this.camPos = [0, 14, 24];
      this.camTarget = [0, 2, 0];
      this.camPitch = 0.3;
      this.sunDir = [0.52, 0.78, 0.35];

      this.opaqueQueue = [];
      this.transparentQueue = [];

      this._initPrograms();
      this._initMeshes();
      this._initShadows();
      this.resize();
    }

    _initPrograms() {
      const gl = this.gl;
      // Sky
      this.skyProg = createProgram(gl, SKY_VS, SKY_FS);
      this.skyLoc = {
        aPos: gl.getAttribLocation(this.skyProg, 'aPos'),
        uPitch: gl.getUniformLocation(this.skyProg, 'uPitch')
      };
      this.skyBuf = gl.createBuffer();
      gl.bindBuffer(gl.ARRAY_BUFFER, this.skyBuf);
      gl.bufferData(gl.ARRAY_BUFFER, new Float32Array([-1, -1, 1, -1, -1, 1, 1, 1]), gl.STATIC_DRAW);

      // Shadow depth pass
      this.shadowProg = createProgram(gl, SHADOW_VS, SHADOW_FS);
      this.shadowLoc = {
        aPos: gl.getAttribLocation(this.shadowProg, 'aPos'),
        uLightVP: gl.getUniformLocation(this.shadowProg, 'uLightVP'),
        uModel: gl.getUniformLocation(this.shadowProg, 'uModel')
      };

      // Main pass
      this.mainProg = createProgram(gl, MAIN_VS, MAIN_FS);
      this.mainLoc = {
        aPos: gl.getAttribLocation(this.mainProg, 'aPos'),
        aNormal: gl.getAttribLocation(this.mainProg, 'aNormal'),
        uVP: gl.getUniformLocation(this.mainProg, 'uVP'),
        uModel: gl.getUniformLocation(this.mainProg, 'uModel'),
        uLightVP: gl.getUniformLocation(this.mainProg, 'uLightVP'),
        uScale: gl.getUniformLocation(this.mainProg, 'uScale'),
        uColor: gl.getUniformLocation(this.mainProg, 'uColor'),
        uAlpha: gl.getUniformLocation(this.mainProg, 'uAlpha'),
        uMatType: gl.getUniformLocation(this.mainProg, 'uMatType'),
        uTime: gl.getUniformLocation(this.mainProg, 'uTime'),
        uCamPos: gl.getUniformLocation(this.mainProg, 'uCamPos'),
        uSunDir: gl.getUniformLocation(this.mainProg, 'uSunDir'),
        uHasShadows: gl.getUniformLocation(this.mainProg, 'uHasShadows'),
        uShadowMap: gl.getUniformLocation(this.mainProg, 'uShadowMap'),
        uShadowTexel: gl.getUniformLocation(this.mainProg, 'uShadowTexel')
      };
    }

    _uploadMesh(geo) {
      const gl = this.gl;
      const vbo = gl.createBuffer();
      gl.bindBuffer(gl.ARRAY_BUFFER, vbo);
      gl.bufferData(gl.ARRAY_BUFFER, geo.verts, gl.STATIC_DRAW);

      const ibo = gl.createBuffer();
      gl.bindBuffer(gl.ELEMENT_ARRAY_BUFFER, ibo);
      gl.bufferData(gl.ELEMENT_ARRAY_BUFFER, geo.idx, gl.STATIC_DRAW);

      return { vbo, ibo, count: geo.idx.length };
    }

    _initMeshes() {
      this.meshes = {
        box: this._uploadMesh(buildBoxGeometry()),
        cyl: this._uploadMesh(buildCylinderGeometry(16)),
        cone: this._uploadMesh(buildConeGeometry(12))
      };
    }

    _initShadows() {
      const gl = this.gl;
      this.hasShadows = false;
      this.shadowSize = 1536;
      if (!this.isWebGL2) return;

      try {
        const tex = gl.createTexture();
        gl.bindTexture(gl.TEXTURE_2D, tex);
        gl.texImage2D(
          gl.TEXTURE_2D, 0, gl.DEPTH_COMPONENT24,
          this.shadowSize, this.shadowSize, 0,
          gl.DEPTH_COMPONENT, gl.UNSIGNED_INT, null
        );
        gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_MIN_FILTER, gl.NEAREST);
        gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_MAG_FILTER, gl.NEAREST);
        gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_WRAP_S, gl.CLAMP_TO_EDGE);
        gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_WRAP_T, gl.CLAMP_TO_EDGE);

        const fbo = gl.createFramebuffer();
        gl.bindFramebuffer(gl.FRAMEBUFFER, fbo);
        gl.framebufferTexture2D(gl.FRAMEBUFFER, gl.DEPTH_ATTACHMENT, gl.TEXTURE_2D, tex, 0);
        gl.drawBuffers([gl.NONE]);
        gl.readBuffer(gl.NONE);

        const status = gl.checkFramebufferStatus(gl.FRAMEBUFFER);
        gl.bindFramebuffer(gl.FRAMEBUFFER, null);
        if (status === gl.FRAMEBUFFER_COMPLETE) {
          this.shadowTex = tex;
          this.shadowFBO = fbo;
          this.hasShadows = true;
        }
      } catch (e) {
        this.hasShadows = false;
      }
    }

    resize() {
      const dpr = Math.min(window.devicePixelRatio || 1, 2);
      const w = Math.max(1, Math.floor(window.innerWidth * dpr));
      const h = Math.max(1, Math.floor(window.innerHeight * dpr));
      if (this.canvas.width !== w || this.canvas.height !== h) {
        this.canvas.width = w;
        this.canvas.height = h;
      }
      this.width = window.innerWidth;
      this.height = window.innerHeight;
      this.fbWidth = w;
      this.fbHeight = h;
    }

    setCamera(eye, target, pitch = 0.3) {
      this.camPos = eye;
      this.camTarget = target;
      this.camPitch = pitch;
      const aspect = this.fbWidth / Math.max(1, this.fbHeight);
      Mat4.perspective(this.projMat, (56 * Math.PI) / 180, aspect, 0.25, 320);
      Mat4.lookAt(this.viewMat, eye, target, [0, 1, 0]);
      Mat4.multiply(this.vpMat, this.projMat, this.viewMat);

      // Update shadow ortho covering the tycoon base, Castle, and neighborhood houses
      const sunDist = 80;
      const lx = this.sunDir[0] * sunDist;
      const ly = this.sunDir[1] * sunDist;
      const lz = 10 + this.sunDir[2] * sunDist;
      Mat4.ortho(this.lightProj, -64, 64, -64, 64, 5, 190);
      Mat4.lookAt(this.lightView, [lx, ly, lz], [0, 4, 10], [0, 1, 0]);
      Mat4.multiply(this.lightVP, this.lightProj, this.lightView);
    }

    beginFrame() {
      this.opaqueQueue.length = 0;
      this.transparentQueue.length = 0;
    }

    // Add a 3D brick / cylinder / cone to the current frame
    draw(meshName, x, y, z, sx, sy, sz, color, matType = MAT.STUD, alpha = 1.0, rx = 0, ry = 0, rz = 0, castShadow = true) {
      const rgb = hexToRgb(color);
      const item = {
        mesh: this.meshes[meshName] || this.meshes.box,
        x, y, z, sx, sy, sz,
        rx, ry, rz,
        r: rgb[0], g: rgb[1], b: rgb[2],
        matType, alpha, castShadow
      };
      if (alpha < 0.99) {
        this.transparentQueue.push(item);
      } else {
        this.opaqueQueue.push(item);
      }
    }

    box(x, y, z, sx, sy, sz, color, matType = MAT.STUD, alpha = 1.0, rx = 0, ry = 0, rz = 0, castShadow = true) {
      this.draw('box', x, y, z, sx, sy, sz, color, matType, alpha, rx, ry, rz, castShadow);
    }

    cyl(x, y, z, radius, height, color, matType = MAT.SMOOTH, alpha = 1.0, rx = 0, ry = 0, rz = 0, castShadow = true) {
      this.draw('cyl', x, y, z, radius * 2, height, radius * 2, color, matType, alpha, rx, ry, rz, castShadow);
    }

    cone(x, y, z, radius, height, color, matType = MAT.SMOOTH, alpha = 1.0, rx = 0, ry = 0, rz = 0, castShadow = true) {
      this.draw('cone', x, y, z, radius * 2, height, radius * 2, color, matType, alpha, rx, ry, rz, castShadow);
    }

    // Draw a 3D beam/laser between two points
    beam(x1, y1, z1, x2, y2, z2, thickness, color, alpha = 0.88) {
      const dx = x2 - x1, dy = y2 - y1, dz = z2 - z1;
      const len = Math.hypot(dx, dy, dz);
      if (len < 0.01) return;
      const mx = (x1 + x2) * 0.5, my = (y1 + y2) * 0.5, mz = (z1 + z2) * 0.5;
      const ry = Math.atan2(dx, dz);
      const horiz = Math.hypot(dx, dz);
      const rx = -Math.atan2(dy, horiz);
      this.draw('box', mx, my, mz, thickness, thickness, len, color, MAT.NEON, alpha, rx, ry, 0, false);
    }

    render(timeSec) {
      const gl = this.gl;

      // 1. Shadow Depth Pass
      if (this.hasShadows) {
        gl.bindFramebuffer(gl.FRAMEBUFFER, this.shadowFBO);
        gl.viewport(0, 0, this.shadowSize, this.shadowSize);
        gl.enable(gl.DEPTH_TEST);
        gl.depthMask(true);
        gl.disable(gl.BLEND);
        gl.enable(gl.CULL_FACE);
        gl.cullFace(gl.FRONT);
        gl.clear(gl.DEPTH_BUFFER_BIT);

        gl.useProgram(this.shadowProg);
        gl.uniformMatrix4fv(this.shadowLoc.uLightVP, false, this.lightVP);

        let lastMesh = null;
        for (let i = 0; i < this.opaqueQueue.length; i++) {
          const it = this.opaqueQueue[i];
          if (!it.castShadow) continue;
          if (it.mesh !== lastMesh) {
            lastMesh = it.mesh;
            gl.bindBuffer(gl.ARRAY_BUFFER, it.mesh.vbo);
            gl.enableVertexAttribArray(this.shadowLoc.aPos);
            gl.vertexAttribPointer(this.shadowLoc.aPos, 3, gl.FLOAT, false, 24, 0);
            gl.bindBuffer(gl.ELEMENT_ARRAY_BUFFER, it.mesh.ibo);
          }
          Mat4.composeTRS(this.modelMat, it.x, it.y, it.z, it.rx, it.ry, it.rz, it.sx, it.sy, it.sz);
          gl.uniformMatrix4fv(this.shadowLoc.uModel, false, this.modelMat);
          gl.drawElements(gl.TRIANGLES, it.mesh.count, gl.UNSIGNED_SHORT, 0);
        }
        gl.cullFace(gl.BACK);
        gl.bindFramebuffer(gl.FRAMEBUFFER, null);
      }

      // 2. Main Pass
      gl.viewport(0, 0, this.fbWidth, this.fbHeight);
      gl.clearColor(0.35, 0.72, 0.99, 1.0);
      gl.clear(gl.COLOR_BUFFER_BIT | gl.DEPTH_BUFFER_BIT);

      // Sky background quad
      gl.disable(gl.DEPTH_TEST);
      gl.depthMask(false);
      gl.disable(gl.CULL_FACE);
      gl.useProgram(this.skyProg);
      gl.bindBuffer(gl.ARRAY_BUFFER, this.skyBuf);
      gl.enableVertexAttribArray(this.skyLoc.aPos);
      gl.vertexAttribPointer(this.skyLoc.aPos, 2, gl.FLOAT, false, 0, 0);
      gl.uniform1f(this.skyLoc.uPitch, this.camPitch);
      gl.drawArrays(gl.TRIANGLE_STRIP, 0, 4);

      // Setup Main 3D Shader
      gl.enable(gl.DEPTH_TEST);
      gl.depthMask(true);
      gl.enable(gl.CULL_FACE);
      gl.cullFace(gl.BACK);
      gl.disable(gl.BLEND);

      gl.useProgram(this.mainProg);
      gl.uniformMatrix4fv(this.mainLoc.uVP, false, this.vpMat);
      gl.uniformMatrix4fv(this.mainLoc.uLightVP, false, this.lightVP);
      gl.uniform1f(this.mainLoc.uTime, timeSec);
      gl.uniform3fv(this.mainLoc.uCamPos, this.camPos);
      gl.uniform3fv(this.mainLoc.uSunDir, this.sunDir);
      gl.uniform1f(this.mainLoc.uHasShadows, this.hasShadows ? 1.0 : 0.0);
      gl.uniform1f(this.mainLoc.uShadowTexel, 1.0 / this.shadowSize);

      if (this.hasShadows) {
        gl.activeTexture(gl.TEXTURE0);
        gl.bindTexture(gl.TEXTURE_2D, this.shadowTex);
        gl.uniform1i(this.mainLoc.uShadowMap, 0);
      }

      const drawList = (list) => {
        let lastMesh = null;
        for (let i = 0; i < list.length; i++) {
          const it = list[i];
          if (it.mesh !== lastMesh) {
            lastMesh = it.mesh;
            gl.bindBuffer(gl.ARRAY_BUFFER, it.mesh.vbo);
            gl.enableVertexAttribArray(this.mainLoc.aPos);
            gl.vertexAttribPointer(this.mainLoc.aPos, 3, gl.FLOAT, false, 24, 0);
            gl.enableVertexAttribArray(this.mainLoc.aNormal);
            gl.vertexAttribPointer(this.mainLoc.aNormal, 3, gl.FLOAT, false, 24, 12);
            gl.bindBuffer(gl.ELEMENT_ARRAY_BUFFER, it.mesh.ibo);
          }
          Mat4.composeTRS(this.modelMat, it.x, it.y, it.z, it.rx, it.ry, it.rz, it.sx, it.sy, it.sz);
          gl.uniformMatrix4fv(this.mainLoc.uModel, false, this.modelMat);
          gl.uniform3f(this.mainLoc.uScale, it.sx, it.sy, it.sz);
          gl.uniform3f(this.mainLoc.uColor, it.r, it.g, it.b);
          gl.uniform1f(this.mainLoc.uAlpha, it.alpha);
          gl.uniform1f(this.mainLoc.uMatType, it.matType);
          gl.drawElements(gl.TRIANGLES, it.mesh.count, gl.UNSIGNED_SHORT, 0);
        }
      };

      // Draw Opaque
      drawList(this.opaqueQueue);

      // Draw Transparent (back-to-front by rough camera distance)
      if (this.transparentQueue.length > 0) {
        const cx = this.camPos[0], cy = this.camPos[1], cz = this.camPos[2];
        this.transparentQueue.sort((a, b) => {
          const da = (a.x - cx) ** 2 + (a.y - cy) ** 2 + (a.z - cz) ** 2;
          const db = (b.x - cx) ** 2 + (b.y - cy) ** 2 + (b.z - cz) ** 2;
          return db - da;
        });
        gl.enable(gl.BLEND);
        gl.blendFunc(gl.SRC_ALPHA, gl.ONE_MINUS_SRC_ALPHA);
        gl.depthMask(false);
        gl.disable(gl.CULL_FACE);
        drawList(this.transparentQueue);
        gl.depthMask(true);
        gl.disable(gl.BLEND);
      }
    }

    projectToScreen(x, y, z) {
      const m = this.vpMat;
      const cx = m[0] * x + m[4] * y + m[8] * z + m[12];
      const cy = m[1] * x + m[5] * y + m[9] * z + m[13];
      const cz = m[2] * x + m[6] * y + m[10] * z + m[14];
      const cw = m[3] * x + m[7] * y + m[11] * z + m[15];
      if (cw <= 0.25) return { visible: false };
      const nx = cx / cw;
      const ny = cy / cw;
      const nz = cz / cw;
      if (nz < -1 || nz > 1 || nx < -1.15 || nx > 1.15 || ny < -1.15 || ny > 1.15) {
        return { visible: false };
      }
      return {
        visible: true,
        x: (nx * 0.5 + 0.5) * this.width,
        y: (0.5 - ny * 0.5) * this.height,
        depth: cw
      };
    }
  }

  window.MAT = MAT;
  window.Engine3D = Engine3D;
})();
