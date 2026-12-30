import Gln.GaussianModel.MaassForms.Variety.Volume.Defs
import Gln.GaussianModel.MaassForms.Variety.Volume.Basic

namespace Maass.Varieties.Volume
open GaussianFoundations GaussianFoundations.Galois Filter Topology
noncomputable section

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {ι : Type} [Fintype ι] {𝓕 : Varieties Ω ι}
  {X Y Z : ∀ n, Sys (Ω n)} {s : Finset ι} {ξ η : 𝓕.Cl} {c g g' δ Λ θ θ' : ℝ} {i : ι} {l t : List ι} {m : ℕ}

def Gains (f : 𝓕.Cl → ℝ) (s : Finset ι) (i : ι) : ℕ → 𝓕.Cl → ℝ → Prop
  | 0, _, g => g ≤ 0
  | m + 1, ξ, g => ∃ (η : _) (δ : ℝ), Nef η ∧ 0 ≤ δ ∧ Below s (η + δ • 𝓕.ruling i) ξ ∧ Gains f s i m η (g - δ * f η)

theorem Gains.mono {f} (h : Gains f s i m ξ g) (b : Below s ξ η) : Gains f s i m η g := by
  cases m with
  | zero => exact h
  | succ m => obtain ⟨_, _, n, d, l, h⟩ := h; exact ⟨_, _, n, d, l.trans b, h⟩

theorem Gains.of_le {f} (h : Gains f s i m ξ g) (le : g' ≤ g) : Gains f s i m ξ g' := by
  induction m generalizing ξ g g' with
  | zero => exact le.trans h
  | succ m e => obtain ⟨_, _, n, d, l, h⟩ := h; exact ⟨_, _, n, d, l, e h (by linarith)⟩

variable [DecidableEq ι]

def w : List ι → 𝓕.Cl → ℝ
  | [] => 1
  | i :: t => fun ξ => sSup {g | ∃ m, Gains (w t) (i :: t).toFinset i m ξ g}

@[simp] theorem w_nil : w [] ξ = 1 := rfl

theorem w_nonneg (l) (ξ : 𝓕.Cl) : 0 ≤ w l ξ := by
  cases l
  exacts [zero_le_one, Real.sSup_nonneg' ⟨0, ⟨0, le_refl (0 : ℝ)⟩, le_rfl⟩]

theorem w_le (h : ∀ m g, Gains (w t) (i :: t).toFinset i m ξ g → g ≤ c) : w (i :: t) ξ ≤ c :=
  csSup_le ⟨0, 0, le_refl (0 : ℝ)⟩ fun g ⟨m, k⟩ => h m g k

theorem w_le_of_bounds {f} (b : 𝓕.BoundsDescents l f) (u : t <:+ l) (h : Nef ξ) : w t ξ ≤ f t ξ := by
  induction t generalizing ξ with
  | nil => exact b.nil h
  | cons i t e =>
    refine w_le fun m => ?_
    induction m generalizing ξ with
    | zero => exact fun g k => le_trans k (b.nonneg u h)
    | succ m k =>
      rintro g ⟨η, δ, n, d, le, r⟩
      obtain rfl | d := d.eq_or_lt
      · exact k h g (by simpa using r.mono (η := ξ) (by simpa using le))
      obtain ⟨a, p, z, le⟩ := le
      have := b.step u h n d p (fun j m => z j (List.mem_toFinset.2 m)) le
      nlinarith [k n _ r, e ((List.suffix_cons ..).trans u) n]

theorem Below.slow (h : Below s (𝓕.cls Y) (𝓕.cls X)) (x : 𝓕.Rational X) (y : 𝓕.Rational Y) :
    ∀ᶠ k in 𝓕.slow, ∀ Λ, 0 ≤ Λ → (𝓕.scale k).hullOver s (fun n => Y n ^ k n) Λ ≤ (𝓕.scale k).hullOver s (fun n => X n ^ k n) Λ := by
  obtain ⟨a, p, z, h⟩ := h
  obtain ⟨V, v⟩ := 𝓕.exists_box p
  rw [← v.cls_eq, ← cls_mul x v.even.rational] at h
  filter_upwards [covers_of_cls_le y (x.mul v.even.rational) h, v.slow] with k ⟨Z, e, c⟩ v' Λ l
  have u := v'.even.mul e
  refine (Covers.hullOver_le (𝓕 := 𝓕.scale k) c (((x.over.mul v.even.over).pows k).mul e.over) (y.over.pows k) l).trans ?_
  convert (hullOver_mul_eq (𝓕 := 𝓕.scale k) (s := s) (x.over.pows k) u.rational (by simpa [u.deg_eq]) l).le using 2
  ext n; simp [mul_pow, mul_assoc]

variable (𝓕) in
def Full (s : Finset ι) (X : ∀ n, Sys (Ω n)) (g : ℝ) : Prop :=
  ∀ᶠ k in 𝓕.slow, ∀ Λ, 0 ≤ Λ → min g Λ ≤ (𝓕.scale k).hullOver s (fun n => X n ^ k n) Λ

theorem Full.mono (h : Full 𝓕 s X g) (l : g' ≤ g) : Full 𝓕 s X g' := Eventually.mono h fun _ h Λ p => (min_le_min_right _ l).trans (h Λ p)

theorem Full.zero (x : 𝓕.Over X) : Full 𝓕 s X 0 := .of_forall fun k _ l => (min_le_left ..).trans (hullOver_nonneg (𝓕 := 𝓕.scale k) (x.pows k) l)

theorem Full.of_lt (h : ∀ g' < g, Full 𝓕 s X g') : Full 𝓕 s X g := by
  obtain ⟨u, -, lt, t⟩ := exists_seq_strictMono_tendsto g
  filter_upwards [eventually_countable_forall.2 fun m => h _ (lt m)] with k h Λ l
  exact le_of_tendsto' (t.min tendsto_const_nhds) fun m => h m Λ l

theorem Full.step (h : Full 𝓕 s Y g) (h' : Full 𝓕 (s.erase i) Y g') (m : i ∈ s) (p : 0 ≤ g') (d : 0 ≤ δ) (x : 𝓕.Rational X) (y : 𝓕.Rational Y)
    (b : Below s (𝓕.cls Y + δ • 𝓕.ruling i) (𝓕.cls X)) : Full 𝓕 s X (g + δ * g') := by
  wlog g0 : 0 ≤ g generalizing g
  · exact (this (.zero y.over) le_rfl).mono (by linarith)
  obtain ⟨V, v⟩ := 𝓕.exists_box (a := Pi.single i δ) (Pi.le_def.1 (Pi.single_nonneg.2 d : (0 : ι → ℝ) ≤ _))
  have e : 𝓕.cls (Y * V) = 𝓕.cls Y + δ • 𝓕.ruling i := by simp [cls_mul y v.even.rational, v.cls_eq, Pi.single_apply]
  filter_upwards [h, h', v.slow, (e ▸ b).slow x (y.mul v.even.rational)] with k h h' v b Λ l
  have q : 0 ≤ g + δ * g' := by positivity
  have n := (newton (𝓕 := 𝓕.scale k) m (y.over.pows k) v g0 p).trans (by simpa [mul_pow, Pi.mul_def] using b _ q)
  have h := h g g0
  have h' := mul_le_mul_of_nonneg_left (h' g' p) d
  rw [min_self] at h h'
  obtain o | o := le_total (g + δ * g') Λ
  · linarith [hullOver_mono (𝓕 := 𝓕.scale k) (s := s) (x.over.pows k) q o, min_le_left (g + δ * g') Λ]
  · linarith [hullOver_le_add (𝓕 := 𝓕.scale k) (s := s) (x.over.pows k) l o, min_le_right (g + δ * g') Λ]

omit [Fintype ι] in
theorem erase_head (n : (i :: t).Nodup) : (i :: t).toFinset.erase i = t.toFinset := by simp [(List.nodup_cons.1 n).1]

theorem Gains.full {f} (h : Gains f s i m (𝓕.cls X) g) (x : 𝓕.Rational X) (mem : i ∈ s) (p : ∀ ξ, 0 ≤ f ξ)
    (e : ∀ Y, 𝓕.Rational Y → Full 𝓕 (s.erase i) Y (f (𝓕.cls Y))) : Full 𝓕 s X g := by
  induction m generalizing X g with
  | zero => exact (Full.zero x.over).mono h
  | succ m k =>
    obtain ⟨_, δ, n, d, b, h⟩ := h
    obtain ⟨Y, y, rfl⟩ := n.exists_cls
    simpa using (k h y).step (e Y y) mem (p _) d x y b

theorem full_w (n : l.Nodup) (x : 𝓕.Rational X) : Full 𝓕 l.toFinset X (w l (𝓕.cls X)) := by
  induction l generalizing X with
  | nil => exact x.slow.mono fun k e Λ l => (hullOver_empty e.rational l).ge
  | cons i t e =>
    refine .of_lt fun g lt => ?_
    obtain ⟨_, ⟨m, h⟩, lt⟩ := exists_lt_of_lt_csSup (by exact ⟨0, 0, le_refl (0 : ℝ)⟩) lt
    exact (h.full x (by simp) (w_nonneg t) fun Y y => erase_head n ▸ e n.of_cons y).mono lt.le

theorem Full.le_prod (h : Full 𝓕 s X g) (x : 𝓕.Rational X) : g ≤ ∏ i ∈ s, 𝓕.deg X i := by
  obtain ⟨k, h, e⟩ := (h.and x.slow).exists
  by_contra! lt
  have p : 0 ≤ ∏ i ∈ s, 𝓕.deg X i := Finset.prod_nonneg fun _ _ => deg_nonneg ..
  have := h g (p.trans lt.le)
  rw [min_self, (Incl.refl e.over).hullOver_eq e.over e lt.le, ← (Incl.refl e.over).hullOver_eq e.over e le_rfl] at this
  exact lt.not_ge (this.trans (price_hullOver_le_of_nonneg e.over p))

theorem Gains.le_w (h : Gains (w t) (i :: t).toFinset i m ξ g) (n : (i :: t).Nodup) (y : Nef ξ) : g ≤ w (i :: t) ξ := by
  obtain ⟨X, x, rfl⟩ := y.exists_cls
  refine le_csSup ⟨∏ i ∈ (i :: t).toFinset, 𝓕.deg X i, ?_⟩ ⟨m, h⟩
  rintro g ⟨m, h⟩
  exact (h.full x (by simp) (w_nonneg t) fun Y y => erase_head n ▸ full_w n.of_cons y).le_prod x

theorem w_mono (n : l.Nodup) (y : Nef η) (b : Below l.toFinset ξ η) : w l ξ ≤ w l η := by
  cases l
  exacts [le_rfl, w_le fun _ _ h => (h.mono b).le_w n y]

theorem w_step (n : (i :: t).Nodup) (x : Nef ξ) (y : Nef η) (d : 0 ≤ δ) (b : Below (i :: t).toFinset (η + δ • 𝓕.ruling i) ξ) :
    w (i :: t) η + δ * w t η ≤ w (i :: t) ξ :=
  le_sub_iff_add_le.1 <| w_le fun m _ h => le_sub_iff_add_le.2 <| Gains.le_w (m := m + 1) ⟨η, δ, y, d, b, by rwa [add_sub_cancel_right]⟩ n x

theorem le_w_smul (n : l.Nodup) (x : Nef ξ) (p : 0 < c) : c ^ l.length * w l ξ ≤ w l (c • ξ) := by
  induction l generalizing ξ with
  | nil => simp
  | cons i t e =>
    refine (le_div_iff₀' (by positivity)).1 <| w_le fun m g h => (le_div_iff₀' (by positivity)).2 ?_
    induction m generalizing ξ g with
    | zero => exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) h).trans (w_nonneg ..)
    | succ m k =>
      obtain ⟨η, δ, y, d, b, h⟩ := h
      have a := w_step n (x.smul p.le) (y.smul p.le) (mul_nonneg p.le d) ((b.smul p.le).congr (by module))
      have k := k y _ h
      have e := mul_le_mul_of_nonneg_left (e n.of_cons y) (mul_nonneg p.le d)
      rw [List.length_cons, pow_succ] at k ⊢
      linarith

theorem w_smul (n : l.Nodup) (x : Nef ξ) (p : 0 ≤ c) : w l (c • ξ) = c ^ l.length * w l ξ := by
  have h {ξ : 𝓕.Cl} {c : ℝ} (x : Nef ξ) (p : 0 < c) : w l (c • ξ) = c ^ l.length * w l ξ := (le_w_smul n x p).antisymm' <| by
    have := le_w_smul n (x.smul p.le) (inv_pos.2 p)
    rwa [inv_smul_smul₀ p.ne', inv_pow, inv_mul_le_iff₀ (by positivity)] at this
  obtain rfl | p := p.eq_or_lt
  · obtain _ | ⟨i, t⟩ := l
    · simp
    have := h .zero two_pos
    have lt : (1 : ℝ) < 2 ^ (t.length + 1) := one_lt_pow₀ one_lt_two (by simp)
    simp only [smul_zero, zero_smul, List.length_cons, zero_pow t.length.succ_ne_zero] at this ⊢
    nlinarith
  · exact h x p

theorem w_pos (n : l.Nodup) (x : Nef ξ) (p : 0 < c) : 0 < w l (ξ + c • 𝓕.rulings) := by
  induction l generalizing c with
  | nil => simp
  | cons i t e =>
    have q := half_pos p
    have le : 𝓕.ruling i ≤ 𝓕.rulings := Finset.single_le_sum (fun j _ => (𝓕.nef_ruling j).nonneg) (Finset.mem_univ i)
    exact (add_pos_of_nonneg_of_pos (w_nonneg ..) (mul_pos q (e n.of_cons q))).trans_le
      (w_step n (nef_ample x p.le) (nef_ample x q.le) q.le (((Below.of_le le).smul q.le).congr (by module)))

def root (l : List ι) (ξ : 𝓕.Cl) : ℝ := w l ξ ^ (l.length : ℝ)⁻¹

theorem root_nonneg (l) (ξ : 𝓕.Cl) : 0 ≤ root l ξ := Real.rpow_nonneg (w_nonneg ..) _

theorem root_pow (e : l ≠ []) (ξ : 𝓕.Cl) : root l ξ ^ l.length = w l ξ := Real.rpow_inv_natCast_pow (w_nonneg ..) (by simpa)

theorem root_mono (n : l.Nodup) (y : Nef η) (b : Below l.toFinset ξ η) : root l ξ ≤ root l η :=
  Real.rpow_le_rpow (w_nonneg ..) (w_mono n y b) (by positivity)

theorem root_smul (n : l.Nodup) (e : l ≠ []) (x : Nef ξ) (p : 0 ≤ c) : root l (c • ξ) = c * root l ξ := by
  rw [root, w_smul n x p, Real.mul_rpow (by positivity) (w_nonneg ..), Real.pow_rpow_inv_natCast p (by simpa), root]

variable (𝓕) in
def Quasiconcave (l : List ι) : Prop := ∀ ⦃ξ η : 𝓕.Cl⦄ ⦃θ θ' g : ℝ⦄, Nef ξ → Nef η → 0 ≤ θ → 0 ≤ θ' → θ + θ' = 1 →
  g ≤ w l ξ → g ≤ w l η → g ≤ w l (θ • ξ + θ' • η)

theorem Quasiconcave.root_add (q : Quasiconcave 𝓕 l) (n : l.Nodup) (e : l ≠ []) (x : Nef ξ) (y : Nef η) : root l ξ + root l η ≤ root l (ξ + η) := by
  obtain a | a := (root_nonneg l ξ).eq_or_lt
  · simpa [← a] using root_mono n (x.add y) (.of_le (le_add_of_nonneg_left x.nonneg))
  obtain b | b := (root_nonneg l η).eq_or_lt
  · simpa [← b] using root_mono n (x.add y) (.of_le (le_add_of_nonneg_right y.nonneg))
  have one {ξ : 𝓕.Cl} (x : Nef ξ) (a : 0 < root l ξ) : 1 ≤ w l ((root l ξ)⁻¹ • ξ) := by
    rw [w_smul n x (by positivity), ← root_pow e, ← mul_pow, inv_mul_cancel₀ a.ne', one_pow]
  have := q (θ := (root l ξ + root l η)⁻¹ * root l ξ) (θ' := (root l ξ + root l η)⁻¹ * root l η) (x.smul (by positivity)) (y.smul (by positivity))
    (by positivity) (by positivity) (by field_simp) (one x a) (one y b)
  rw [mul_smul, mul_smul, smul_inv_smul₀ a.ne', smul_inv_smul₀ b.ne', ← smul_add] at this
  have : 1 ≤ root l _ := Real.one_le_rpow this (by positivity)
  rwa [root_smul n e (x.add y) (by positivity), one_le_inv_mul₀ (by positivity)] at this

theorem Quasiconcave.gain {δ' p : ℝ} (q : Quasiconcave 𝓕 l) (n : l.Nodup) (x : Nef ξ) (y : Nef η) (a : 0 ≤ θ) (b : 0 ≤ θ') (one : θ + θ' = 1)
    (d : 0 ≤ δ) (d' : 0 ≤ δ') (h : p ≤ δ * w l ξ) (h' : p ≤ δ' * w l η) : p ≤ (θ * δ + θ' * δ') * w l (θ • ξ + θ' • η) := by
  obtain rfl | e := eq_or_ne l []
  · simp only [w_nil, mul_one] at *
    nlinarith [mul_le_mul_of_nonneg_left h a, mul_le_mul_of_nonneg_left h' b, congrArg (· * p) one]
  obtain p0 | p0 := le_or_gt p 0
  · exact p0.trans (mul_nonneg (by positivity) (w_nonneg ..))
  have k {ξ : 𝓕.Cl} {δ : ℝ} (h : p ≤ δ * w l ξ) : 0 < root l ξ ∧ p * (root l ξ ^ l.length)⁻¹ ≤ δ := by
    have : 0 < w l ξ := (w_nonneg ..).lt_of_ne fun z => by rw [← z] at h; linarith
    exact ⟨Real.rpow_pos_of_pos this _, by rwa [root_pow e, mul_inv_le_iff₀ this]⟩
  have c := (convexOn_zpow (-l.length)).2 (k h).1 (k h').1 a b one
  have pos : 0 < θ * root l ξ + θ' * root l η := convex_Ioi (0 : ℝ) (k h).1 (k h').1 a b one
  have r := q.root_add n e (x.smul a) (y.smul b)
  rw [root_smul n e x a, root_smul n e y b] at r
  simp only [smul_eq_mul, zpow_neg, zpow_natCast] at c
  rw [← root_pow e]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pos.le r _) (by positivity))
  rw [← mul_inv_le_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left c p0.le, mul_le_mul_of_nonneg_left (k h).2 a, mul_le_mul_of_nonneg_left (k h').2 b]

theorem Quasiconcave.gains {m' : ℕ} (q : Quasiconcave 𝓕 t) (n : (i :: t).Nodup) (x : Nef ξ) (y : Nef η) (a : 0 ≤ θ) (b : 0 ≤ θ') (one : θ + θ' = 1)
    (h : Gains (w t) (i :: t).toFinset i m ξ g) (h' : Gains (w t) (i :: t).toFinset i m' η g) : g ≤ w (i :: t) (θ • ξ + θ' • η) := by
  induction e : m + m' using Nat.strong_induction_on generalizing m m' ξ η θ θ' g with | _ N k => ?_
  obtain _ | m := m
  · exact le_trans h (w_nonneg ..)
  obtain _ | m' := m'
  · exact le_trans h' (w_nonneg ..)
  obtain ⟨α, δ, u, d, l, h⟩ := h
  obtain ⟨β, δ', v, d', l', h'⟩ := h'
  wlog o : δ' * w t β ≤ δ * w t α generalizing m m' ξ η θ θ' α β δ δ'
  · rw [add_comm]
    exact this y x b a (by linarith) m' m (by omega) β δ' v d' l' h' α δ u d l h (not_le.1 o).le
  obtain ⟨c, ⟨c0, c1⟩, ce⟩ : δ' * w t β ∈ (· * w t α) '' .Icc 0 δ :=
    intermediate_value_Icc d (by fun_prop) ⟨by simpa using mul_nonneg d' (w_nonneg t β), o⟩
  have r := Nef.smul (sub_nonneg.2 c1) (𝓕.nef_ruling i)
  have h : Gains (w t) (i :: t).toFinset i (m + 1) _ (g - δ' * w t β) := ⟨α, δ - c, u, sub_nonneg.2 c1, .rfl, by convert h using 1; linarith⟩
  have k := k (m + 1 + m') (by omega) (u.add r) v a b one h h' rfl
  have p := q.gain n.of_cons (u.add r) v a b one c0 d'
    (ce.ge.trans (mul_le_mul_of_nonneg_left (w_mono n.of_cons (u.add r) (.of_le (le_add_of_nonneg_right r.nonneg))) c0)) le_rfl
  have := w_step (δ := θ * c + θ' * δ') n ((x.smul a).add (y.smul b)) (((u.add r).smul a).add (v.smul b)) (by positivity)
    (((l.smul a).add (l'.smul b)).congr (by module))
  linarith

theorem quasiconcave (n : l.Nodup) : Quasiconcave 𝓕 l := by
  induction l with
  | nil => exact fun _ _ _ _ _ _ _ _ _ _ h _ => h
  | cons i t e =>
    refine fun ξ η θ θ' g x y a b one h h' => le_of_forall_lt_imp_le_of_dense fun c lt => ?_
    have k {ξ : 𝓕.Cl} (h : g ≤ w (i :: t) ξ) : ∃ m, Gains (w t) (i :: t).toFinset i m ξ c := by
      obtain ⟨_, ⟨m, h⟩, lt⟩ := exists_lt_of_lt_csSup (by exact ⟨0, 0, le_refl (0 : ℝ)⟩) (lt.trans_le h)
      exact ⟨m, h.of_le lt.le⟩
    exact (e n.of_cons).gains n x y a b one (k h).choose_spec (k h').choose_spec

theorem root_add (n : l.Nodup) (e : l ≠ []) (x : Nef ξ) (y : Nef η) : root l ξ + root l η ≤ root l (ξ + η) := (quasiconcave n).root_add n e x y

theorem root_concave (n : l.Nodup) (e : l ≠ []) (x : Nef ξ) (y : Nef η) (a : 0 ≤ θ) (b : 0 ≤ θ') :
    θ * root l ξ + θ' * root l η ≤ root l (θ • ξ + θ' • η) := by
  simpa only [root_smul n e x a, root_smul n e y b] using root_add n e (x.smul a) (y.smul b)

theorem root_ample_le (n : l.Nodup) (e : l ≠ []) (x : Nef ξ) (p : 0 ≤ c) (d : 0 ≤ δ) :
    root l (ξ + ((1 + δ) * c) • 𝓕.rulings) ≤ (1 + δ) * root l (ξ + c • 𝓕.rulings) := by
  rw [← root_smul n e (nef_ample x p) (by positivity)]
  exact root_mono n ((nef_ample x p).smul (by positivity)) ((Below.of_le (x.smul d).nonneg).congr (by module))

end
end Maass.Varieties.Volume
