import Gln.GaussianModel.SteinbergForms.Canonical.Twins.DiagonalReadings

noncomputable section
namespace SteinbergForms.Canonical.PairedFactors
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filling Filter Topology Finset
open Cover.Lengths (Reads value)

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {X : Target Y} {ι κ : Type} [Finite ι] [Fintype κ]
  {S U : Set Site} {A : Y.Pt → K.Sub ι} {B : Y.Pt → K.Sub Unit} {g : Equiv.Perm Site} {v w u : Width} {b c e θ d ε : ℝ} {ψ : Cell X.G} {r r' : Reader X}
  {div : Width → Filling.Divisor n}
set_option linter.unusedSectionVars false

def _root_.SteinbergForms.Canonical.Target.Pack.Z {D} (p : X.Pack w D) (ψ : Cell X.G) (y : Y.Pt) := p.R.K (X.pt y) ψ ⊔ p.φ.ker

structure Reader.Fills (r : Reader X) (B : Y.Pt → K.Sub Unit) (θ b c e : ℝ) : Prop where
  size : r.size = r.R.unit * c
  le : (1 - e) * (r.R.unit * c * b * θ) ≤ r.length θ B (ball 0)

variable (X div) in
def Wide : Prop := ∀ u : Width, ∀ e ∈ Set.Ioc (0 : ℝ) 1, ∃ E, ∃ c > 0, ∃ b > 0, ∀ θ ≥ 1, ∀ S : Set Site, S.Countable → ∃ (U B w : _) (_ : Line X U B w b e), Disjoint S U ∧
  X.G.vol (w + u) ≤ (1 + e) * c ∧ ∀ {v} (p : X.Pack v (div v)), (∀ i, e < v i) → v ≤ u → p.R.sites ⊆ S → ∃ h, (Reader.mk p E h).Fills B θ b c e

namespace Pair
variable (h : Pair (S ∪ U) r r' g) (ℓ : Line X U B w b e) (s : S.Countable) (off : Disjoint S U) (p : 0 < θ) (fill : r.Fills B θ b c e)
include h ℓ s off p fill

theorem le_length (f : X.V.Fits r'.R ψ) (a : Fam Y S A) {M} (i : M ≤ ball 0) (o : Lies (r'.R.sites ∪ S) M) :
    r.R.unit * c * b * ((Y.gauss.mean fun y => dep θ M (sub (A y ⊔ (r'.Z ψ y).pow ι))) - r'.R.unit * ψ.area * Nat.card ι * θ * e) ≤
      r.length θ (r'.pad g ψ fun y => A y ⊔ (B y).pow ι) (move g M) := by
  have := h.fresh; have := h.off; have := a.on; have := r'.on_Z
  have fix s m := h.fix s (.inl m)
  have z := mul_nonneg r'.R.unit_pos.le ψ.area_nonneg
  have x := r.le_length (c := r'.R.unit * ψ.area * Nat.card ι) p (s.union (r'.R.countable.image g)) ℓ.countable (by sites) (by sites) (a.inl.sup (h.fam f).pow.inr)
    ℓ.fam (Lies.copy (by sites) fix) (move_le_ball.2 i) (fun y => by rw [excess_pad, r'.excess_top_perm_eq f]; gcongr; simpa using excess_le_rk₂ ⊤ (A y)) ℓ.corank
  have q y : dep θ (move g M) (sub (A y ⊔ (perm g (r'.Z ψ y)).pow ι)) = dep θ M (sub (A y ⊔ (r'.Z ψ y).pow ι)) := by
    rw [← dep_move g M, move_sub]; simp [On.fixed (a.on y) fix]
  simp only [q, sup_right_comm _ _ ((B _).pow ι), fill.size] at x
  linear_combination x + r'.R.unit * ψ.area * Nat.card ι * fill.le

theorem le_length_ball (f : X.V.Fits r'.R ψ) (a : Fam Y S A) :
    θ * (r.R.unit * c * b * (r'.R.unit * ψ.area) * ((Y.gauss.mean fun y => exc ⊤ (A y)) - Nat.card ι * e)) ≤
      r.length θ (r'.pad g ψ fun y => A y ⊔ (B y).pow ι) (ball 0) := by
  have x := h.le_length ℓ s off p fill f a le_rfl (by simp)
  have := h.off'; have := a.on; have := r'.on_Z
  have q y := excess_pad (A := A y) (Q := r'.Z ψ y)
  simp only [dep_ball p.le, q, move_ball, r'.excess_top_Z_eq_unit_mul_area f, Weight.const_mul] at x; linarith

variable {T : κ → Stalk K X.G X.P} {χ : κ → Cell X.G} {R : K.Sub (κ × Unit ⊕ ι)} (mem : ∀ k, X.V.Fits (T k) (χ k)) (on : ∀ k, (T k).sites ⊆ S)
  (o : On S R) (pos : 0 < d) (near : ∀ k x, dist ((T k).K x ((χ k).lower d)) ((T k).K x (χ k)) < e) (c₀ : 0 < c) (b₀ : 0 < b) (e₀ : 0 < e)
  (big : ∀ i, 0 ≤ v i ∧ e + v i < r.R.width i ∧ r.R.width i + w i + r'.R.width i + v i < u i ∧ ∀ k, (T k).width i + X.V.bound * (χ k).peak i ≤ v i)
  (vol : X.G.vol u ≤ (1 + e) * c) (eq : A = fun y => R.relImage (Stalk.block T (fun k => (χ k).lower d) (X.pt y)))
include mem on o pos near c₀ b₀ e₀ big vol eq

theorem excess_sup_pow_le_mean_excess_add : ∀ᶠ ψ in X.G.thin, exc ⊤ (joint r r' g ψ fun y => A y ⊔ (B y).pow ι) ≤
    r.R.unit * c * b * (r'.R.unit * ψ.area) * ((Y.gauss.mean fun y => exc ⊤ (A y)) + (5 * Nat.card κ + 2 * Nat.card ι) * e) := by
  filter_upwards [r.thin, r'.thin, h.eventually_excess_top_joint_le (u := u) ℓ (by simp) (fun i => by linarith [big i]) fun i => by linarith [big i],
    eventually_all.2 fun k => h.excess_top_joint_sup_twig_le (u := u) ℓ (by simp) (mem k) ((on k).trans (by simp)) (off.symm.mono_right (on k)) pos
      (fun i => by linarith [big i, (big i).2.2.2 k, (T k).width_pos i]) fun i => by linarith [big i, (big i).2.2.2 k]] with ψ t t' zero twig
  have j := h.sections t t'
  have dS : Disjoint Y.sites S := j.disjoint.mono_right (by simp)
  have a k := (X.fam (X.lower (mem k) d) (dS.mono_right (on k))).mono (on k)
  have := r.R.unit_pos; have := r'.R.unit_pos; have := ψ.area_nonneg
  have z : 0 ≤ r.R.unit * c * b * (r'.R.unit * ψ.area) := by positivity
  have low {ι} [Finite ι] {A : _ → K.Sub ι} (a : Fam Y S A) := h.le_length_ball ℓ s off p fill t'.1 a
  generalize hN : r.R.unit * c * b * (r'.R.unit * ψ.area) = N at *
  have x := (j.pad (S := S) ℓ.fam).deficit (c := N) (e := N * e) (fun {ι _ A} a => by
    have := low a
    grw [r.length_eq le_rfl, ← r.null_le, dep_ball p.le, mul_le_mul_iff_right₀ p] at this
    grw [joint, inf_le_left]; linarith) a o
  have oJ : On Sᶜ (joint r r' g ψ B) := by
    have u := ℓ.fam.inl.sup ((h.fam t'.1).pow (ι := Unit)).inr
    have v := ℓ.fam.inl.sup ((h.symm.fam t.2).pow (ι := Unit)).inr
    replace u := u.reads.on (ℓ.countable.union (r'.R.countable.image _)) u.on
    replace v := v.reads.on (ℓ.countable.union (r.R.countable.image _)) v.on
    have := h.fresh; have := h.symm.fresh; have := h.off; have := h.off'; have := on_wide (ι := Unit) r.on_ρ; have := on_wide (ι := Unit) r'.on_ρ
    refine Class.inf _ (by unfold Reader.null; sites) (On.mono (On.image (S := Sᶜ) (by unfold Reader.null; sites) g) ?_)
    rintro _ ⟨s, m, rfl⟩ k; exact m (g.injective (h.fix _ (.inl k)) ▸ k)
  have split {ι} [Finite ι] {A : _ → K.Sub ι} (a : Fam Y S A) {C} (o : On S C) :
      exc ⊤ (joint r r' g ψ fun y => A y ⊔ (B y).pow ι) ≤ N * (1 + e) * exc ⊤ C + exc C (joint r r' g ψ fun y => A y ⊔ (B y).pow ι) := by
    have := exc_nonneg ⊤ C
    grw [excess_triangle₄ _ (C ⊔ (joint r r' g ψ B).pow ι), excess_pad, excess_sup_le₂, zero, vol, ← hN,
      excess_eq_zero₂.2 ((j.pow ℓ.fam.inr).trans (j.mono ℓ.fam.pow.inr (a.inl.sup ℓ.fam.pow.inr) fun _ => le_sup_right))]
    exact le_of_eq (by ring)
  have y := split (.const o dS) o
  rw [excess_eq_zero₂.2 ((j.pad (S := S) ℓ.fam).const o)] at y
  grw [sum_le_card_nsmul _ _ (2 * N * e)] at x
  · simp only [card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card] at x
    have k : exc ⊤ R ≤ Nat.card κ + Nat.card ι := by simpa [-Nat.card_eq_fintype_card] using excess_le_rk₂ ⊤ R
    simp only [eq, Stalk.block]; linear_combination x + y + N * e * k
  · intro k _
    have := (T k).unit_pos; have := (χ k).area_nonneg
    have q x : exc ⊤ ((T k).K x (χ k)) = exc ⊤ (T k).space + (T k).unit * (χ k).area := by simp [← X.exc_K (mem k) x, excess_of_ge₂]
    have m : (1 + e) * (exc ⊤ (T k).space + (T k).unit * (χ k).area) - 2 * e ≤ Y.gauss.mean fun y => exc ⊤ ((T k).K (X.pt y) ((χ k).lower d)) :=
      Y.gauss.mean.const_le fun y => by
        have a := excess_triangle₄ ⊤ ((T k).K (X.pt y) ((χ k).lower d)) ((T k).K (X.pt y) (χ k))
        have b : exc ⊤ ((T k).K (X.pt y) (χ k)) ≤ 1 := by simpa using excess_le_rk₂ (⊤ : K.Sub Unit) _
        rw [← q (X.pt y)]; linear_combination a + e * b + ((excess_le_dist₂ ..).trans (near k (X.pt y)).le)
    grw [split (a k) (On.mono (T k).on_space (on k))]
    simp only [pow_unit, sup_comm (B _)] at twig ⊢
    grw [twig k, vol, ← m, ← hN]; exact le_of_eq (by ring)

theorem transfer : ∀ᶠ ψ in X.G.thin, ∀ {H N M}, Weighs Y H N → (∀ y, Lies S (H y)) → M ≤ ball 0 → Lies (r'.R.sites ∪ S) M → (wide ι r'.ρ).act M ≤ N.left _ →
    r'.Fills B θ b c e → (Y.gauss.mean fun y => dep θ M (sub (A y ⊔ (r'.Z ψ y).pow ι))) ≤
      r'.R.unit * ψ.area * ((Y.gauss.mean fun y => dep θ (H y) (sub (A y))) + θ * ((5 * Nat.card κ + 4 * Nat.card ι) * e)) := by
  filter_upwards [r.thin, r'.thin, h.excess_sup_pow_le_mean_excess_add ℓ s off p fill mem on o pos near c₀ b₀ e₀ big vol eq] with ψ t t' few H N M k oH i m l fill'
  have dS : Disjoint Y.sites S := h.off.mono r.subset (by simp)
  have a : Fam Y S A := eq ▸ (((Fam.pi fun k => (X.fam (X.lower (mem k) d) (dS.mono_right (on k))).mono (on k)).comap _).inf (.const o dS)).map _
  have x := h.le_length ℓ s off p fill t'.1 a i m
  have y := h.symm.le_length_ball ℓ s off p fill' t.2 a
  have := h.symm.fresh; have := h.off'; have := a.on; have := ℓ.fam.on; have := r.R.unit_pos; have := r'.R.unit_pos; have := ψ.area_nonneg
  have z := r'.length_le p k ((a.inl.sup ℓ.fam.pow.inr).inl.sup (h.symm.fam t.2).pow.inr) i l
  have q y : dep θ (H y) (sub (A y ⊔ (B y).pow ι ⊔ (perm g⁻¹ (r.Z ψ.star y)).pow ι)) ≤ r.R.unit * ψ.area * b * dep θ (H y) (sub (A y)) := by
    have := dep_nonneg θ (H y) (sub (A y))
    grw [dep_pad p.le ((h.symm.fam t.2).on y), dep_pad p.le (ℓ.fam.on y), r.excess_top_perm_eq t.2, Cell.area_star, ℓ.corank, ← mul_assoc]
  grw [fill'.size, Y.gauss.mean.mono q, Weight.const_mul] at z
  rw [Cell.area_star] at y
  refine le_of_mul_le_mul_left ?_ (show 0 < r.R.unit * c * b by positivity)
  linear_combination x + y + z + θ * few + (core r r' g ψ (fun y => A y ⊔ (B y).pow ι) p i).2

end Pair

theorem exists_small (p : v.Pos) (C : ℝ) (z : 0 < ε) : ∃ e > 0, e ≤ 1 ∧ C * e ≤ ε ∧ ∀ i, e < v i :=
  ((eventually_le_nhds one_pos).and <| (((continuous_const_mul C).tendsto' 0 0 (by simp)).eventually_le_const z).and (eventually_all.2 fun i => eventually_lt_nhds (p i))).exists_gt

theorem Wide.generates (W : Wide X div) (z : v.Pos) (pos : 0 < ε) : ∃ C > 0, ∀ θ ≥ 1, ∀ p : X.Pack v (div v), ∀ᶠ ψ in X.G.thin, ∀ I ≤ ball 0, Lies p.R.sites I →
    ψ.area * (p.R.unit * θ * (1 - ε) - C * dep θ (ball 0) I) ≤ Y.gauss.mean fun y => dep θ I (sub (p.Z ψ y)) := by
  obtain ⟨e, e₀, e₁, small, lt⟩ := exists_small z 3 pos
  obtain ⟨E, c, c₀, b, b₀, W⟩ := W (v + v + 1) e ⟨e₀, e₁⟩
  refine ⟨(c * b)⁻¹, by positivity, fun θ one p => ?_⟩
  have θ₀ : 0 < θ := by positivity
  obtain ⟨U, B, w, ℓ, d, vol, W⟩ := W θ one _ p.R.countable
  obtain ⟨k, fill⟩ := W p lt (fun i => by simp; linarith [z i]) le_rfl
  set r := Reader.mk p E k
  obtain ⟨g, h, -⟩ := exists_pair (r := r) (r' := r) ℓ.countable ℓ.countable d d
  have wd : r.R.width = v := p.width_eq
  filter_upwards [r.thin, h.product (u := w + (v + v + 1)) ℓ le_rfl (wd ▸ lt) (fun i => by simp [wd]; linarith) ℓ.countable θ₀] with ψ t x I i o
  replace x := x _ le_rfl I i (by simp) (Lies.inl o)
  change Lies r.R.sites I at o
  change _ * (r.R.unit * _ * _ - _) ≤ Y.gauss.mean fun y => dep θ I (sub (r.Z ψ y))
  have := h.fresh; have := h.off; have := r.subset; have := r.on_Z; have := r.R.unit_pos; have := ψ.area_nonneg
  have y := r.length_le θ₀ (.const (M := move g I) (by sites)) (ℓ.fam.inl.sup (h.fam t.1).pow.inr) (move_le_ball.2 i) r.jet_le_left
  have q y : dep θ (move g I) (sub (B y ⊔ (perm g (r.Z ψ y)).pow Unit)) ≤ b * dep θ I (sub (r.Z ψ y)) := by
    have := dep_nonneg θ I (sub (r.Z ψ y))
    grw [pow_unit, sup_comm, ← pow_unit (B y), dep_pad θ₀.le (ℓ.fam.on y), ← move_sub, dep_move, ℓ.corank]
  grw [fill.size, Y.gauss.mean.mono q, Weight.const_mul] at y
  have l : r.length θ B (ball 0) ≤ dep θ (ball 0) I + r.length θ B I := by rw [r.length_eq i, r.length_eq le_rfl]; exact dep_triangle θ₀.le ..
  simp only [dep_ball θ₀.le, r.excess_top_Z_eq_unit_mul_area t.2, mean_const, Cell.area_star, ball_smul, twist_zero, fill.size] at x
  grw [← small]
  refine le_of_mul_le_mul_left ?_ (show 0 < r.R.unit * c * b by positivity)
  have inv : c * b * (c * b)⁻¹ = 1 := by field_simp
  linear_combination x + y + r.R.unit * ψ.area * (l + 2 * fill.le + θ * b * r.R.unit * vol - dep θ (ball 0) I * inv)

theorem _root_.SteinbergForms.Canonical.Target.IsFun.exists_off {A'} (f : X.IsFun A') (close : (Y.gauss.mean fun y => dist (A y) (A' y)) ≤ ε / 4)
    (s : S.Countable) (u : U.Countable) (d : Disjoint S U) (o : ∀ y, On U (A y)) (p : 0 < θ)
    (z : 0 < ε) : ∃ (κ : Type) (_ : Fintype κ) (T : κ → Stalk K X.G X.P) (χ : κ → Cell X.G) (R V : _), Set.Countable V ∧ Disjoint S V ∧ U ⊆ V ∧
      (∀ k, X.V.Fits (T k) (χ k)) ∧ (∀ k, (T k).sites ⊆ V) ∧ On V (R : K.Sub (κ × Unit ⊕ ι)) ∧ ∀ᶠ d in 𝓝 0,
        letI G y := sub (R.relImage (Stalk.block T (fun k => Cell.lower (χ k) d) (X.pt y)))
        (Y.gauss.mean fun y => dep θ (G y) (sub (A y)) + dep θ (sub (A y)) (G y)) ≤ θ * ε := by
  obtain ⟨κ, _, T, χ, R, m, l⟩ := f θ p (ε / 4) (by positivity)
  obtain ⟨V, v, r⟩ := exists_on R
  have c := v.union (Set.countable_iUnion fun k => (T k).countable)
  obtain ⟨g, fix, k⟩ := exists_perm_disjoint u c s d
  refine ⟨κ, .ofFinite _, fun k => (T k).move g, χ, perm g R, _, u.union (c.image g), d.union_right k, by simp, fun k => X.move (m k) g,
    fun k => (Set.image_mono fun _ m => .inr (Set.mem_iUnion_of_mem k m)).trans Set.subset_union_right, On.inr (On.image (On.inl r) g), ?_⟩
  filter_upwards [X.near_block m (half_pos z)] with δ near
  have e (C D : K.Sub ι) : θ * distMod θ C D = dep θ (sub C) (sub D) + dep θ (sub D) (sub C) := by
    simp only [distMod, excMod, dep, lat, sup_comm]; field_simp
  grw [← mul_le_mul_iff_right₀ p, ← Weight.const_mul] at l
  simp only [e] at l
  refine (Y.gauss.mean.mono (g := fun y => dep θ (sub (R.relImage (Stalk.block T χ (X.pt y)))) (sub (A' y)) +
    dep θ (sub (A' y)) (sub (R.relImage (Stalk.block T χ (X.pt y)))) + θ * (dist (A y) (A' y) + ε / 2)) fun y => ?_).trans
    (by grw [Weight.map_add, l, Weight.const_mul, Weight.map_add, mean_const, close]; linarith)
  have q : (perm g R).relImage (Stalk.block (fun k => (T k).move g) (fun k => (χ k).lower δ) (X.pt y)) =
      perm g (R.relImage (Stalk.block T (fun k => (χ k).lower δ) (X.pt y))) := by simp [Stalk.block]
  have n := (dist_relImage R R _ _).trans (add_le_add (dist_self R).le (near (X.pt y)))
  rw [q]; nth_rw 1 2 [← On.fixed (o y) fix]; simp only [← move_sub, dep_move]
  generalize R.relImage (Stalk.block T χ _) = C, R.relImage (Stalk.block T (fun k => (χ k).lower δ) _) = D at n ⊢
  have k (C D : K.Sub ι) : dep θ (sub C) (sub D) ≤ θ * exc C D := by grw [dep_sub_le p.le _ D C, dep_of_le (inf_le_left.trans le_sup_right), zero_add]
  grw [dep_triangle p.le (sub D) (sub C), dep_triangle p.le (sub C) (sub (A' y)) (sub (A y)), dep_triangle p.le (sub (A y)) (sub C),
    dep_triangle p.le (sub (A y)) (sub (A' y)), k C D, k D C, k (A y), k _ (A y), ← zero_add (ε / 2), ← n, dist_eq_excess_add_excess, dist_eq_excess_add_excess]
  linarith

theorem Wide.transfer (W : Wide X div) (packs : X.Packs div) (p : X.Pack v (div v)) {A'} (f : X.IsFun A')
    (close : (Y.gauss.mean fun y => dist (A y) (A' y)) ≤ ε / 8) (u : U.Countable) (d : Disjoint p.R.sites U)
    (o : ∀ y, On U (A y)) (one : 1 ≤ θ) (z : 0 < ε) : ∃ E, ∀ᶠ ψ in X.G.thin, ∀ {H N M}, Weighs Y H N → (∀ y, Lies U (H y)) → M ≤ ball 0 →
      Lies (p.R.sites ∪ U) M → (wide ι ((Y.gauss.jet _ E).comp p.φ)).act M ≤ N.left _ → (Y.gauss.mean fun y => dep θ M (sub (A y ⊔ (p.Z ψ y).pow ι))) ≤
        p.R.unit * ψ.area * ((Y.gauss.mean fun y => dep θ (H y) (sub (A y))) + θ * ε) := by
  have θ₀ : 0 < θ := by positivity
  obtain ⟨κ, _, T, χ, R, S, s, dS, le, mem, on, oR, near⟩ := f.exists_off (ε := ε / 2) (by linarith) p.R.countable u d o θ₀ (half_pos z)
  have v₀ : v.Pos := p.width_eq ▸ p.R.width_pos
  obtain ⟨e, e₀, e₁, small, lt⟩ := exists_small v₀ (5 * Nat.card κ + 4 * Nat.card ι) (half_pos z)
  obtain ⟨δ, δ₀, near, near'⟩ := (near.and (eventually_all.2 fun k => X.near (mem k) e₀)).exists_gt
  obtain ⟨t, t₀, big⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun i => eventually_all.2 fun k =>
    eventually_ge_atTop ((T k).width i + X.V.bound * (χ k).peak i))).exists
  obtain ⟨q, dq⟩ := packs (fun _ => e + 2 * t) (fun _ => by positivity) S s
  obtain ⟨E, c, c₀, b, b₀, W⟩ := W (v + fun _ => e + 4 * t) e ⟨e₀, e₁⟩
  obtain ⟨V, B, w, ℓ, dV, vol, W⟩ := W θ one _ (s.union (p.R.countable.union q.R.countable))
  obtain ⟨k, fill⟩ := W q (fun _ => by linarith) (fun i => by simp; linarith [v₀ i]) (by sites)
  obtain ⟨k', fill'⟩ := W p lt (fun i => by simp; positivity) (by sites)
  obtain ⟨g, h, -⟩ := exists_pair (r := ⟨q, E, k⟩) (r' := ⟨p, E, k'⟩) (s.union ℓ.countable) s
    (by have := p.sites_eq.ge; have := q.sites_eq.le; dsimp only [Reader.R]; sites) (by dsimp only [Reader.R]; sites)
  use E
  filter_upwards [X.thin_fits p.mem, h.transfer (v := fun _ => t) ℓ s (by sites) θ₀ fill mem on oR δ₀ near' c₀ b₀ e₀
    (fun i => ⟨t₀.le, by simp [Reader.R, q.width_eq]; linarith, by simp [Reader.R, p.width_eq, q.width_eq]; linarith, big i⟩) vol rfl] with ψ fit x H N M a oH i m l
  replace x := x a (fun y => Lies.mono (oH y) le) i (by dsimp only [Reader.R]; sites) l fill'
  have oG y : On S (R.relImage (Stalk.block T (fun k => (χ k).lower δ) (X.pt y))) := by have a k x ψ := On.mono ((T k).on_K x ψ) (on k); unfold Stalk.block; sites
  obtain ⟨G, hG⟩ : ∃ G : _ → _, ∀ y, R.relImage (Stalk.block T (fun k => (χ k).lower δ) (X.pt y)) = G y := ⟨_, fun _ => rfl⟩
  simp only [hG] at x oG near
  have oZ y : On p.R.sites (p.Z ψ y) := Reader.on_Z ⟨p, E, k'⟩ ψ y
  have eZ y : exc ⊤ (p.Z ψ y) = p.R.unit * ψ.area := Reader.excess_top_Z_eq_unit_mul_area ⟨p, E, k'⟩ fit y
  have y := Y.gauss.mean.mono fun y => dep_pad_le (A := A y) (B := G y) θ₀.le (oZ y) M
  have z := Y.gauss.mean.mono fun y => dep_triangle θ₀.le (H y) (sub (A y)) (sub (G y))
  simp (disch := fun_prop) only [eZ, Weight.map_add, Weight.const_mul] at y z near
  simp only [show Reader.Z ⟨p, E, k'⟩ = p.Z from rfl, Reader.R] at x
  have := p.R.unit_pos; have := ψ.area_nonneg
  linear_combination x + y + p.R.unit * ψ.area * (z + near + θ * small)

end SteinbergForms.Canonical.PairedFactors
