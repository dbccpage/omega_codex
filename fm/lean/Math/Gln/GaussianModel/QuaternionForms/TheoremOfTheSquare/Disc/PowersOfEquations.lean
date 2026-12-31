import Gln.GaussianModel.QuaternionForms.TheoremOfTheSquare.PowerSeries.Monic

noncomputable section
namespace QuaternionForms.Square
open GaussianFoundations.Laurent
open scoped PowerSeries ENNReal

variable {F D R ι : Type} [VField F] [VComplete F] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] {S : Scaling F D} {Δ : Disc S}
  [CommMonoid R] [Stage R] {O P Q T P' Q' : Profile D} {κ r s : ℝ} {B d : ℕ}

structure Fine (κ : ℝ) (B : ℕ) : Prop where
  one : 1 < κ
  le {x : ℝ} : x ≤ B → x * κ ≤ x + 1 / 2

theorem exists_fine (B : ℕ) : ∃ κ, Fine κ B := ⟨1 + (2 * (B + 1 : ℝ))⁻¹, lt_add_of_pos_right _ (by positivity), fun l => by field_simp; linarith⟩
theorem Fine.mono (h : Fine κ B) (l : d ≤ B) : Fine κ d := ⟨h.one, fun o => h.le (o.trans (mod_cast l))⟩
theorem Fine.pos (h : Fine κ B) : 0 < κ := one_pos.trans h.one

def Comp (P Q T : Profile D) : Prop := ∀ {a b c : ℝ}, 0 ≤ a → 0 ≤ b → a + b ≤ c → (a • P).Fits (b • Q) (c • T)

theorem isEqn_one : Δ.IsEqn 0 Q 1 := ⟨fun _ _ => by simp, fun _ _ => by simp⟩

theorem isEqn_pow {f : Pair F} (h : Δ.IsEqn P (κ • P) f) (p : 0 < κ) (a : ℕ) : Δ.IsEqn ((a : ℝ) • P) ((a * κ) • P) (f ^ a) := by
  induction a with
  | zero => rw [pow_zero]; convert isEqn_one; ext; simp
  | succ a q =>
    rw [pow_succ]; convert PreDisc.IsEqn.mk (Δ.vanishes_mul q.1 h.1) (Δ.spans_mul q.2 h.2) <;> ext <;>
      simp (disch := positivity) only [Profile.smul_apply, Profile.add_apply, max_eq_left] <;> push_cast <;> ring

theorem C_mem_deep {w : 𝒪 F} (h : s ≤ v (w : F)) : PowerSeries.C w ∈ deep s := fun m => by
  rw [PowerSeries.C, MvPowerSeries.coeff_C]; split_ifs <;> simp [h]

theorem depth_id : (Point.id F).depth = 1 := by simp [Point.depth]

theorem Comp.cover (h : Comp P Q T) (l : .ofReal r ≤ Δ.G Q (.id F) (.id F)) {a b c : ℝ} (p : 0 ≤ a) (q : 0 ≤ b) (o : a + b ≤ c) :
    Δ.K (c • T) ≤ Δ.K (a • P) ⊔ deep (b * r) := by
  simpa using Δ.covering (x := .id F) (y := .id F) (h p q o) (s := b * r) (by grw [Δ.G_smul, ENNReal.ofReal_mul q, l])

namespace Space
variable {M : Space F R} {e : Edge} {j : Option (Fin 3)} {f g h w w' X Z U V : R} {I I' J J' K K' : RIdeal (𝒪 F)⟦X⟧}

variable (Δ M) in
def Near (e : Edge) (r : R) (P : Profile D) (κ : ℝ) : Prop := M.Eqn Δ e r P (κ • P)

theorem Near.prod {f : ι → R} {P : ι → Profile D} (h : ∀ i, M.Near Δ e (f i) (P i) κ) (t : Finset ι) : M.Near Δ e (∏ i ∈ t, f i) (∑ i ∈ t, P i) κ := by
  induction t using Finset.cons_induction with
  | empty => exact ⟨1, one_apart, by simp, isEqn_one⟩
  | cons i t _ q =>
    obtain ⟨a, p, x, h⟩ := h i; obtain ⟨b, q, y, k⟩ := q
    rw [Finset.prod_cons, Finset.sum_cons]
    exact ⟨a * b, mul_apart p q, by rw [map_mul, map_mul, x, y], Δ.vanishes_mul h.1 k.1, (Δ.spans_mul h.2 k.2).mono fun _ => (mul_add ..).ge⟩

variable (Δ M) in
def Btw (e : Edge) (r : R) (I J : RIdeal (𝒪 F)⟦X⟧) : Prop := ∃ f, f ⫫ Δ.frames ∧ M.ψ r = ev Δ.toSeriesSpace e f ∧ Δ.pair f ∈ I ∧ J ≤ img (Δ.pair f)

theorem Near.btw (h : M.Near Δ e f P κ) (p : 0 < κ) (a : ℕ) : M.Btw Δ e (f ^ a) (Δ.K ((a : ℝ) • P)) (Δ.K ((a * κ) • P)) :=
  let ⟨f, o, x, h⟩ := h
  ⟨f ^ a, pow_apart o, by rw [map_pow, map_pow, x], (PreDisc.vanishes_iff (pow_apart o)).1 (isEqn_pow h p a).1,
    (PreDisc.spans_iff (pow_apart o)).1 (isEqn_pow h p a).2⟩

theorem Num.snd (h : M.Num Δ e.snd w κ) (a : ℕ) : M.Btw Δ e (w ^ a) (deep a) (deep (a * κ)) := by
  obtain ⟨w, o, x, h⟩ := h
  refine ⟨ConfigurationRing.var F 1 (w ^ a), by apart, by rw [map_pow, map_pow, map_pow, x, ev_snd o], ?_⟩
  rw [Δ.pair_snd (pow_apart (o.symm.apply 0).symm)]; exact ⟨C_mem_deep (by simpa using (h.pow a).le), deep_le_img (w := w ^ a) (h.pow a)⟩

theorem Num.fst (h : M.Num Δ e.fst w κ) (a : ℕ) : M.Btw Δ e (w ^ a) (Δ.orderOver (𝒪.ofConst F) a) (Δ.orderOver (𝒪.ofConst F) (a * κ)) := by
  obtain ⟨w, o, x, h⟩ := h
  refine ⟨ConfigurationRing.var F 0 (w ^ a), by apart, by rw [map_pow, map_pow, map_pow, x, ev_fst o], ?_⟩
  have p : w ^ a ⫫ Δ.frame := pow_apart (Δ.apart_frame o)
  rw [Δ.pair_fst (pow_apart (o.symm.apply 0).symm), Δ.actOver_apply, ← RIdeal.push_img]
  exact ⟨RIdeal.mem_push _ (by simpa using Δ.act_mul_mem_order p (h.pow a).le (f := 1) (s' := 0) (by simp [Δ.order_of_nonpos])),
    RIdeal.push_mono _ (Δ.order_le_img p ((h.pow a).mono (by simp) le_rfl))⟩

theorem Btw.le (p : M.Btw Δ e h I I') (q : M.Btw Δ e f J' J) (r : M.Btw Δ e g K' K) (l : I ≤ J ⊔ K) : ⟪h⟫ ≤ ⟪f⟫ ⊔ ⟪g⟫ := by
  obtain ⟨a, oa, x, p, -⟩ := p; obtain ⟨b, ob, y, -, q⟩ := q; obtain ⟨c, oc, z, -, r⟩ := r
  obtain ⟨Φ, o, -⟩ := exists_transfer (T := Δ.toSeriesSpace) ![a, b, c] (by simp [Fin.forall_fin_succ, *]) e
  simp only [M.model.le_iff, Model.of_sup, Model.of_im, x.trans (o 0), y.trans (o 1), z.trans (o 2), ← RIdeal.push_img Φ, ← RIdeal.push_sup]
  exact RIdeal.push_mono _ (img_le.2 (sup_le_sup q r (l p)))

theorem Btw.ker (p : M.Btw Δ e f (Δ.K P) (Δ.K Q)) :
    M.model.of ⟪f⟫ ≤ ker Δ.toSeriesSpace e (Δ.K P) ∧ ker Δ.toSeriesSpace e (Δ.K Q) ≤ M.model.of ⟪f⟫ := by
  obtain ⟨a, oa, x, p, q⟩ := p
  obtain ⟨Φ, o, k⟩ := exists_transfer (fun _ : Unit => a) (fun _ => oa) e
  rw [Model.of_im, x, o (), k _ (Δ.isKernel _), k _ (Δ.isKernel _), ← RIdeal.push_img Φ]
  exact ⟨RIdeal.push_mono _ (img_le.2 p), RIdeal.push_mono _ q⟩

variable (k : Fine κ B)
include k

theorem bin_near (comp : Comp P Q T) (l : d ≤ Δ.G Q (.id F) (.id F)) (p : M.Near Δ e h T κ) (q : M.Near Δ e f P κ) (r : M.Num Δ e.snd w κ) :
    Bin B h f (w ^ d) := fun a b c o o' => by
  have z := k.pos
  rw [← pow_mul]; refine (p.btw z c).le (q.btw z a) (r.snd _) ?_
  rw [← Nat.add_one_le_iff] at o; rify at o o'
  convert comp.cover (Δ := Δ) (r := d) (a := a * κ) (b := b * κ) (c := c) (by simpa) (by positivity) (by positivity) (by linarith [k.le o'.le]) using 3
  push_cast; ring

theorem bin_far (comp : Comp Q.adj P T) (l : Δ.G T (.id F) (.id F) ≤ .ofReal s) (ls : 0 ≤ s) (hd : ∀ a < B, (a + 1 / 2) * s ≤ (a + 1) * d)
    (p : M.Near Δ e f P κ) (q : M.Near Δ e g Q κ) (r : M.Num Δ e.snd w κ) : Bin B (w ^ d) f g := fun a b c o o' => by
  have z := k.pos
  rw [← pow_mul, sup_comm]; refine (r.snd _).le (q.btw z b) (p.btw z a) ?_
  have := Δ.deep_le (x := .id F) (y := .id F) (s := d * c) (comp (a := b * κ) (b := a * κ) (c := (a + b : ℕ) * κ) (by positivity) (by positivity)
    (by push_cast; linarith)) (by simp [depth_id]) (by simp [depth_id]) <| by
      grw [Δ.G_smul, l, ← ENNReal.ofReal_mul' ls, k.le (mod_cast o'.le), hd _ o', mul_comm]; gcongr; exact_mod_cast o
  simpa using this

theorem tri (c₁ : Comp P Q O) (c₂ : Comp O P'.adj T) :
    (M.Near Δ .u U T κ → M.Near Δ .x X Q κ → M.Near Δ .z Z P' κ → M.Near Δ .v V P κ → Tri B U X Z V) ∧
    (M.Near Δ .v V T κ → M.Near Δ .x X P' κ → M.Near Δ .z Z Q κ → M.Near Δ .u U P κ → Tri B V X Z U) := by
  have z := k.pos
  have key {a b c d : ℕ} (o : a + b + c + 1 < d) (o' : a + b + c ≤ B) := ker_le Δ.toPreDisc
    (c₁ (a := c * κ) (b := a * κ) (by positivity) (by positivity) le_rfl)
    (c₂ (b := b * κ) (c := d) (by positivity) (by positivity) (by rify at o o'; linarith [k.le o']))
  simp only [Profile.adj_smul, Profile.adj_adj] at key
  constructor <;> intro p q r s a b c d o o' <;> rw [M.model.le_iff, Model.of_sup, Model.of_sup] <;>
    refine (p.btw z d).ker.1.trans (le_trans ?_ (sup_le_sup (sup_le_sup (q.btw z a).ker.2 (r.btw z b).ker.2) (s.btw z c).ker.2))
  · exact (key o (by omega)).1.trans (by rw [sup_assoc, sup_comm])
  · exact (key (a := b) (b := a) (c := c) (by omega) (by omega)).2.trans (by rw [sup_right_comm, sup_assoc, sup_comm])

theorem origin (comp : Comp O O O) (adj : O.adj = O) (pos : 0 < O.mass) (p : M.Near Δ e f O κ) (q : M.Num Δ e.fst w' κ) (r : M.Num Δ e.snd w κ)
    {a c m : ℕ} (hc : a * O.mass + 1 ≤ c) (l : m + c ≤ B) : ⟪w ^ (m + c)⟫ ≤ ⟪f ^ a⟫ ⊔ ⟪w' ^ m⟫ ∧ ⟪w' ^ (m + c)⟫ ≤ ⟪f ^ a⟫ ⊔ ⟪w ^ m⟫ := by
  have z := k.pos
  have mass {x : ℝ} (p : 0 ≤ x) : ((x / O.mass) • O).mass = x := by rw [Profile.mass_smul, max_eq_left (by positivity)]; field_simp
  have fits := comp (a := a * κ) (b := m * κ / O.mass) (c := (m + c : ℕ) / O.mass) (by positivity) (by positivity) <| by
    rify at l; push_cast; field_simp; linarith [k.le (x := a * O.mass + m) (by linarith)]
  have G {x : ℝ} (p : 0 ≤ x) : Δ.G ((x / O.mass) • O) (.id F) (Δ.residue.origin _) = .ofReal x := by
    rw [Δ.G_origin_right Δ.residue.depth_origin, mass p, depth_id, mul_one]
  have h₁ := Δ.deep_le fits (by simp [depth_id]) (by simp) (G (by positivity)).le
  have h₂ := Δ.covering fits (G (by positivity)).ge
  rw [Δ.ker_origin, mass (by positivity), PreDisc.ker_id] at h₁ h₂; rw [Profile.adj_smul, adj] at h₁
  exact ⟨(r.snd _).le (p.btw z a) (q.fst m) h₁, (q.fst _).le (p.btw z a) (r.snd m) h₂⟩

theorem origin_sub (comp : Comp O O O) (adj : O.adj = O) (pos : 0 < O.mass) (p : M.Near Δ e f O κ) (q : M.Num Δ e.fst w' κ) (r : M.Num Δ e.snd w κ)
    {a c m : ℕ} (hc : a * O.mass + 1 ≤ c) (l : m ≤ B) : ⟪w' ^ m⟫ ≤ ⟪f ^ a⟫ ⊔ ⟪w ^ (m - c)⟫ := by
  obtain o | o := le_total m c
  · simp [o]
  · simpa [o] using (origin k comp adj pos p q r hc (m := m - c) (by omega)).2

end Space

theorem gauss [Fintype ι] {P : ι → Profile D} (o : ι) (inside : ∀ i, ∀ {a b : ℝ}, a < b → a • P i ⋐ b • P i)
    (near : ∀ i, ∃ C, Comp (P o) C (P i) ∧ .ofReal r ≤ Δ.G C (.id F) (.id F)) (mean : ∑ i, P i = (Fintype.card ι : ℝ) • Q) (pr : 0 < r) {a j : ℝ}
    (pj : 0 ≤ j) (ps : 0 ≤ s) (l : s + j < a) : Δ.K (a • Q) ≤ Δ.K (j • P o) ⊔ deep (s * r) := by
  have pa : 0 < a := by linarith
  have pN : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.2 ⟨o⟩
  generalize eN : Fintype.card ι = N at mean pN
  obtain ⟨c, u, pu, ea, small⟩ : ∃ (c : ℕ) (u : ℝ), 0 < u ∧ a = (c + 3) * N * u ∧ 5 * (N * u) ≤ a - s - j := by
    obtain ⟨c, h⟩ := exists_nat_ge (5 * a / (a - s - j))
    rw [div_le_iff₀ (by linarith)] at h
    exact ⟨c, a / ((c + 3) * N), by positivity, by field_simp, by field_simp; linarith⟩
  obtain ⟨κ, k⟩ := exists_fine (c * N + c + 2); have z := k.pos
  obtain ⟨f, w, hf, hw, af, ff, fw⟩ : ∃ (f : ι → Pair F) (w : 𝒪 F), (∀ i, Δ.IsEqn (u • P i) (κ • u • P i) (f i)) ∧ Within (u * r) (κ * (u * r)) (w : F) ∧
      (∀ i, f i ⫫ Δ.frames) ∧ Pairwise (f · ⫫ f ·) ∧ ∀ i, w ⫫ Δ.pair (f i) := by
    choose f _ hf using fun i => Δ.exists_eqn (P := u • P i) (Q := κ • u • P i)
      (by convert inside i (lt_mul_left pu k.one) using 1; ext; simp [pu.le, z.le, mul_assoc, mul_nonneg]) ()
    obtain ⟨w, -, hw⟩ := exists_small (F := F) (mul_pos pu pr).le (lt_mul_left (mul_pos pu pr) k.one) ()
    obtain ⟨a, o⟩ := exists_frame Δ.frames
    obtain ⟨c, inj⟩ := Countable.exists_injective_nat ι
    exact ⟨fun i => fresh a (c i + 1) (f i), fresh a 0 w, fun _ => PreDisc.isEqn_smul.2 (hf _), hw.smul _, fun _ => o.of_frame (fresh_apart ..),
      fun _ _ n => fresh_apart_fresh _ (by simpa using inj.ne n) .., fun _ => .symm (Act.apply_apart
      (Δ.lies_pair.of_frame ((o.apply 0).of_frame (fresh_apart ..))).symm (fresh_apart_fresh _ (by simp) ..))⟩
  obtain ⟨R, _, ψ, g, eg⟩ := exists_monoid (f := fun o : Option ι => o.elim (PowerSeries.C w) fun i => Δ.pair (f i)) <| by
    rintro (_ | i) (_ | j) n
    exacts [.refl _, (Series.C_apart₁ (fw _)).comm, (Series.C_apart₁ (fw _)).symm.comm, (ff (by simpa using n)).comm.map Δ.pair]
  obtain ⟨_, ⟨M⟩⟩ := exists_model ψ 0
  have btw (t : Finset ι) (n : ℕ) : M.of ⟪(∏ i ∈ t, g i) ^ n⟫ ≤ Δ.K ((n * u) • ∑ i ∈ t, P i) ∧
      Δ.K ((n * κ * u) • ∑ i ∈ t, P i) ≤ M.of ⟪(∏ i ∈ t, g i) ^ n⟫ := by
    obtain ⟨b, o, x, h⟩ : ∃ b, b ⫫ Δ.frames ∧ ψ (∏ i ∈ t, g i) = Δ.pair.toRingHom b ∧ Δ.IsEqn (u • ∑ i ∈ t, P i) (κ • u • ∑ i ∈ t, P i) b := by
      induction t using Finset.cons_induction with
      | empty => exact ⟨1, one_apart, by simp, by convert isEqn_one; ext; simp⟩
      | cons i t _ q =>
        obtain ⟨b, q, y, h⟩ := q
        rw [Finset.prod_cons, Finset.sum_cons]
        exact ⟨f i * b, mul_apart (af i) q, by rw [map_mul, map_mul, eg, y]; rfl, (Δ.vanishes_mul (hf i).1 h.1).mono fun _ => (mul_add ..).le,
          (Δ.spans_mul (hf i).2 h.2).mono fun _ => by simp [mul_add]⟩
    rw [M.of_im, map_pow, x, ← map_pow, img_le]
    refine ⟨(PreDisc.vanishes_iff (pow_apart o)).1 ((isEqn_pow h z n).1.mono fun _ => ?_),
      (PreDisc.spans_iff (pow_apart o)).1 ((isEqn_pow h z n).2.mono fun _ => ?_)⟩ <;>
      simp (disch := positivity) only [Profile.smul_apply, max_eq_left, mul_assoc, le_refl]
  have one (i) := btw {i}; simp only [Finset.prod_singleton, Finset.sum_singleton] at one
  have ew (n : ℕ) : M.of ⟪g none ^ n⟫ = img (PowerSeries.C (w ^ n)) := by simp [eg]
  have bin (i) (_ : i ∈ Finset.univ) : Bin (c + 2) (g (some i)) (g o) (g none ^ 1) := fun a b n p q => by
    obtain ⟨C, comp, l⟩ := near i
    have := k.le (x := a + b) (by norm_cast; omega); rw [← Nat.add_one_le_iff] at p; rify at p
    rw [M.le_iff, M.of_sup, pow_one, ew]
    exact (one i n).1.trans ((comp.cover l (b := b * κ * u) (by positivity) (by positivity) (by nlinarith only [p, this, pu])).trans
      (sup_le_sup (one o a).2 (deep_le_img (w := w ^ b) ((hw.pow b).mono le_rfl (by linarith)))))
  have reg (n : ℕ) : Reg (⊥ ⊔ ⟪g o ^ n⟫) (g none) := by
    obtain ⟨m, -, h⟩ := exists_monic (hf o) (af o) 0; rw [pair, Δ.perm_zero, one_smul] at h
    obtain ⟨a, p⟩ := Frame.exists_fresh (Δ.pair (f o))
    have := ((h.div (φ := .id _) .id (t := fun _ : Unit => w) p.symm (fun _ _ => rfl) (fun _ => fw o) fun _ => (Series.C_apart₁ (fw o)).comm).pow n).reg_sup
      (S := ∅) (s := w) (by simp) (Submonoid.subset_closure ⟨(), rfl⟩) fun c => by simp [𝒪.ext_iff, hw.unit.mul_right_eq_zero]
    rw [bot_sup_eq]; simpa [Reg, M.le_iff, eg] using! this
  have h := (gauss_le bin reg le_rfl 1).trans (sup_le bot_le (pw_le_pow_sup_pow ⌊j / u⌋₊))
  simp only [min_self, Finset.sum_const, Finset.card_univ, eN, smul_eq_mul, mul_one, Nat.add_sub_cancel] at h
  rw [M.le_iff, M.of_sup, ew] at h
  refine le_trans (Δ.anti fun σ => ?_) ((btw _ _).2.trans (h.trans (sup_le_sup ((one o _).1.trans (Δ.anti fun σ => ?_))
    (img_le.2 (C_mem_deep ((hw.pow _).mono ?_ le_rfl).le)))))
  · have := k.le (x := (c + 2 : ℕ)) (by norm_cast; omega)
    simp (disch := positivity) only [mean, Profile.smul_apply, max_eq_left]; have q := Q.nonneg σ
    grw [this, ea]; push_cast; nlinarith only [show 0 ≤ N * u * Q σ by positivity]
  · have := (div_lt_iff₀ pu).1 (Nat.lt_floor_add_one (j / u))
    exact mul_le_mul_of_nonneg_right (max_le_max (by push_cast; linarith) le_rfl) (by simp)
  · have h₁ := (le_div_iff₀ pu).1 (Nat.floor_le (a := j / u) (by positivity))
    have h₂ : (c * N : ℝ) ≤ (c * N - ⌊j / u⌋₊ : ℕ) + ⌊j / u⌋₊ := by norm_cast; omega
    rw [← mul_assoc]; gcongr ?_ * _; nlinarith only [h₁, h₂, ea, small, pu, show 0 ≤ N * u by positivity]

end QuaternionForms.Square
