import Gln.GaussianModel.SteinbergForms.Canonical.Twins.BoundedSections

namespace SteinbergForms.Canonical.PairedFactors
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filling Filter Topology
open Cover.Lengths (Reads value)
variable {K : Lin} [Tensor K] [ValuedField K] {ι : Type} [Finite ι] {S U : Set Site} {D θ Θ ε e b c k l s τ : ℝ} {u w : Width} {M M' N N' P : K.Mod ι}

section
variable {A : K.Sub ι}

theorem dep_deeper (p : 0 ≤ D) (i : M ≤ ball 0) (A) : dep (D + θ) (twist D M) (sub A) = dep θ M (sub A) := by
  rw [dep_eq ((twist_le _ p).trans i), dep_eq i, ← len_twist D M _]; simp [add_comm]

theorem dep_sup (i : M' ≤ ball 0) (M N) : dep Θ (M' ⊔ M) N = dep Θ M (M' ⊔ N) + dep Θ M' N := by
  rw [dep_split le_sup_left i, dep, sup_inf_assoc_of_le _ i, sup_comm M' (_ ⊓ _), len_sup_of_le (le_sup_of_le_right le_sup_left)]; rfl

theorem dep_layer (p : 0 ≤ θ) (i : M ≤ ball 0) (A B) : dep Θ M (twist θ M ⊔ sub A) ≤ dep Θ M (sub B) + θ * exc B A := by
  grw [← dep_mono le_rfl (le_sup_right : sub B ≤ twist θ M ⊔ _), dep_eq i, dep_eq i, ← sup_assoc, ← sup_assoc]
  exact len_sub_le _ _ _ _ p le_sup_right

theorem dep_window (p : 0 ≤ θ) (h : sub A ≤ N) (k : sub A ≤ N') (l : M ≤ P) (i : P ≤ ball 0) :
    dep Θ M N' + dep Θ P N ≤ dep Θ M N + θ * exc ⊤ A + dep Θ (twist θ P) N + dep Θ (twist θ P) N' := by
  have j := (twist_le P p).trans i
  have x := (dep_mono (θ := Θ) le_sup_right le_rfl).trans_eq (dep_sup j M N')
  have y := dep_layer (Θ := Θ) p i A ⊤
  have z := len_le_add_lost l (show ball Θ ⊔ (twist θ P ⊔ sub A) ≤ ball Θ ⊔ (twist θ P ⊔ N) by gcongr)
  simp only [← dep_eq i, ← dep_eq (l.trans i)] at z
  rw [dep_of_le (N := sub ⊤) (by simp)] at y
  linarith [dep_split (θ := Θ) (twist_le P p) j N, dep_mono (θ := Θ) (le_refl M) (sup_le_sup_left k (twist θ P)),
    dep_mono (θ := Θ) (le_refl M) (le_sup_right : N ≤ twist θ P ⊔ N)]

theorem dep_gap (d : 0 ≤ D) (p : 0 < θ) (l : M ≤ P) (i : P ≤ ball 0) (h : ∀ t > 0, dep t P (sub A) = t * s) :
    dep (D + θ) (twist D P) (M ⊔ sub A) ≤ θ * s - (dep (D + θ) M (sub A) - dep (D + θ) (twist θ M) (sub A)) := by
  have j := (twist_le P d).trans i
  have x := dep_sup (Θ := D + θ) j M (sub A)
  have y := dep_split (θ := D + θ) (twist_le P d) j (sub A)
  have z := len_le_add_lost l (show ball (D + θ) ⊔ (twist D P ⊔ sub A) ≤ ball D ⊔ sub A by
    grw [i, twist_ball, ball_le_ball (show D ≤ D + θ by linarith)]; simp)
  have k : D * s ≤ dep D P (sub A) := d.eq_or_lt.elim (fun e => by simpa [← e] using dep_nonneg ..) (h D · |>.ge)
  simp only [← dep_eq i, ← dep_eq (l.trans i)] at z
  rw [dep_deeper d i, h θ p] at x y
  rw [sup_comm, dep_sup (l.trans i)] at x
  linarith [h (D + θ) (by linarith), add_comm θ D ▸ dep_deeper (θ := D) p.le (l.trans i) A]

end

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {Y : Fibre n K} {X : Target Y} {A B : Y.Pt → K.Sub ι} {r r' : Reader X} {g : Equiv.Perm Site} {ψ : Cell X.G}
set_option linter.unusedSectionVars false

theorem Reader.le_window (r : Reader X) {Z : Y.Pt → K.Sub Unit} {I : K.Mod Unit} (D₀ : 0 ≤ D) (p : 0 < θ) (cS : S.Countable) (cU : U.Countable)
    (d : Disjoint (r.R.sites ∪ U) S) (d' : Disjoint r.R.sites U) (a : Fam Y S Z) (k : Fam Y U A) (o : Lies S I) (i : I ≤ ball 0) (j : M ≤ ball 0)
    (ra : ∀ y, exc ⊤ (Z y) ≤ c) (rb : ∀ y, exc ⊤ (A y) ≤ b) (m : Lies (r.R.sites ∪ U) M) :
    r.size * b * (Y.gauss.mean fun y => dep θ I (sub (Z y))) ≤ c * (r.size * b * θ - (r.length (D + θ) A M - r.length (D + θ) A (twist θ M))) +
      r.length (D + θ) (fun y => A y ⊔ (Z y).pow ι) (I • M) := by
  refine of_general p r.size_nonneg a cS (r.R.countable.union cU) d o i ra rb fun W le o f => ?_
  have := a.on; have := k.on; have := r.on_J; have := r.subset; have := k.reads.on cU k.on
  have w := le.trans i
  have e y : dep θ (W.pow ι) (sub (A y ⊔ (Z y).pow ι)) = exc ⊤ (A y) * dep θ W (sub (Z y)) := by
    have u : W.pow ι ≤ ball 0 := by grw [w, ball_pow]
    have := dep_split (θ := θ) u u ((sub (Z y)).pow ι ⊔ sub (A y))
    rw [← sup_assoc, ← pow_sup, dep_pow (U := Uᶜ) p.le (by sites), dep_pow (U := Uᶜ) p.le (by sites), dep_split w w (sub _)] at this
    rw [sup_comm, Hom.map_sup, Lax.map_pow]; linarith
  have q : W.pow ι ⊡ lat r.J = W • (lat r.J).right ι := by rw [← lat_right, smul_lat, product_lat]; ext; simp; tauto
  have J : (lat r.J).right ι ≤ ball 0 := by grw [lat_le_ball, ball_right]
  have gap := dep_gap (A := (value Y A).left _) (s := r.size * Y.gauss.mean fun y => exc ⊤ (A y)) D₀ p (r.jet_le j) J fun t p => by
    have := r.full p k le_rfl
    simp only [ball_product, twist_zero, dep_ball p.le, Weight.const_mul] at this
    rw [Lax.map_left, this]; ring
  rw [Lax.map_left, ← act_twist, ← length, ← length, mul_left_comm] at gap
  have c₀ : 0 ≤ c := (exc_nonneg ..).trans (ra Y.gauss.mean.nonempty.some)
  grw [← smul_le_left le, ← gap, ← Y.gauss.mean.congr e, ← r.full p (k.inl.sup a.pow.inr) (by grw [w, ball_pow]), length,
    (k.reads.sup a.reads.pow).value_eq, q, SteinbergRankThree.act_smul o (On.mono (on_wide r.on_ρ) (by sites)) (by sites)]
  rw [← Lax.map_left, ← dep_deeper D₀ ((smul_le_self w).trans J), ← smul_twist, Lax.map_left]
  have v := r.jet_le_ball j
  have t := (twist_le _ D₀).trans J
  have := Lies.act m (On.inl (on_wide r.on_ρ))
  generalize (wide ι r.ρ).act M = V at *
  generalize value Y A = C at *
  refine (dep_triangle (by positivity) _ (W • (ball (D + θ) ⊔ (V ⊔ (sub C).left _))) _).trans (add_le_add ?_ (dep_le_of_le ?_ ((smul_le_self w).trans v)))
  · rw [dep_eq t]
    refine (len_mono inf_le_left le_sup_right (Within.smul .rfl (by within))).trans ?_
    rw [len_smul_right _ _ _]; exact mul_le_mul_of_nonneg_right f (len_nonneg ..)
  · rw [smul_sup_eq, smul_sup_eq, sup_left_comm]
    exact sup_le_sup_left (sup_le_sup (smul_le_self w) ((smul_le_self w).trans (by gcongr; simp))) _

structure Reader.Inside (r : Reader X) (S : Set Site) (A : Y.Pt → K.Sub ι) (D θ e : ℝ) (M : K.Mod ι) : Prop where
  le : M ≤ ball 0
  lies : Lies (r.R.sites ∪ S) M
  jets : ∃ H N, Weighs Y H N ∧ (∀ y, Lies S (H y)) ∧ (wide ι r.ρ).act (twist θ M) ≤ N.left _ ∧ (Y.gauss.mean fun y => dep (D + θ) (H y) (sub (A y))) ≤ e
  fibres : ∀ᶠ ψ in X.G.thin, (Y.gauss.mean fun y => dep (D + θ) (twist θ M) (sub (A y ⊔ (r.Z ψ y).pow ι))) ≤ r.R.unit * ψ.area * e

theorem Reader.Inside.mono (h : r.Inside S B D θ e M) (l : B ≤ A) : r.Inside S A D θ e M :=
  have ⟨H, N, a, b, c, d⟩ := h.jets
  ⟨h.le, h.lies, ⟨H, N, a, b, c, d.trans' (Y.gauss.mean.mono fun y => by gcongr; exact l y)⟩,
    h.fibres.mono fun _ k => k.trans' (Y.gauss.mean.mono fun y => by gcongr; exact l y)⟩

namespace Pair
variable (h : Pair S r r' g) (ℓ : Line X S A w b τ) (d : 0 ≤ D) (p : 0 < θ) (m : r.Inside S A D θ e M)
include h ℓ d p m

theorem le_window (f : X.V.Fits r'.R ψ) {I} (i : I ≤ ball 0) (o : Lies r'.R.sites I) : r.size * b * (Y.gauss.mean fun y => dep θ I (sub (r'.Z ψ y))) ≤
    r'.R.unit * ψ.area * (r.size * (b * θ + e) - r.length (D + θ) A M) + r.length (D + θ) (r'.pad g ψ A) (move g I • M) := by
  have x := r.le_window d p (r'.R.countable.image _) ℓ.countable h.fresh h.off (h.fam f) ℓ.fam (Lies.image o g) (move_le_ball.2 i) m.le (r'.excess_top_perm_eq f _ · |>.le) ℓ.corank m.lies
  obtain ⟨H, N, a, o, l, near⟩ := m.jets
  have y := r.length_le (add_pos_of_nonneg_of_pos d p) a ℓ.fam ((twist_le _ p.le).trans m.le) l h.off fun y => Lies.compl (o y) h.off
  have := r'.R.unit_pos; have := ψ.area_nonneg; have := r.size_nonneg
  simp only [← move_sub, dep_move] at x
  linear_combination x + r'.R.unit * ψ.area * (y + r.size * near)

variable (m' : r'.Inside S A D θ e M')
include m'

theorem outside : ∀ᶠ ψ in X.G.thin, r.length (D + θ) (r'.pad g ψ A) (twist θ (M ⊔ move g M')) ≤ 2 * r.size * (r'.R.unit * ψ.area * e) := by
  filter_upwards [r'.thin, m'.fibres] with ψ t near'
  obtain ⟨H, N, a, o, l, near⟩ := m.jets
  have z := add_pos_of_nonneg_of_pos d p
  have k := ℓ.fam.inl.sup ((h.fam t.1).pow (ι := ι)).inr
  have i := (twist_le _ p.le).trans m.le
  have j := (move_le_ball (g := g)).2 ((twist_le _ p.le).trans m'.le)
  have off := h.off.union_right h.apart
  have o' : Lies r.R.sitesᶜ (move g (twist θ M')) := Lies.compl (Lies.copy (by have := m'.lies; sites) h.fix) off
  have x := r.length_le z a k i l off fun y => Lies.compl (o y) h.off
  have y := r.length_le z (.const (Lies.mono o' (compl_le_compl r.subset))) k j (r.jet_le_left o') off fun _ => o'
  have := h.fresh; have := ℓ.fam.on; have := r'.R.unit_pos; have := ψ.area_nonneg; have := r.size_nonneg
  have e₁ y := dep_pad (M := H y) (A := A y) z.le ((h.fam t.1).on y)
  have e₂ y : dep (D + θ) (move g (twist θ M')) (sub (A y ⊔ (perm g (r'.Z ψ y)).pow ι)) = dep (D + θ) (twist θ M') (sub (A y ⊔ (r'.Z ψ y).pow ι)) := by
    rw [← dep_move g (twist θ M'), move_sub]; simp [On.fixed (ℓ.fam.on y) h.fix]
  simp only [e₁, e₂, r'.excess_top_perm_eq t.1, Weight.const_mul] at x y
  rw [r.length_eq i] at x; rw [r.length_eq j] at y
  grw [Hom.map_sup, ← move_twist, r.length_eq (sup_le i j), dep_sup i, ← le_sup_right]
  linear_combination x + y + r.size * (near' + r'.R.unit * ψ.area * near)

theorem window (wide : ∀ i, τ < r.R.width i) (le : ∀ i, r.R.width i + w i + r'.R.width i < u i) (size : r.size = r.R.unit * c) (size' : r'.size = r'.R.unit * c)
    (long : r.R.unit * l ≤ r.length (D + θ) A M) (long' : r'.R.unit * l ≤ r'.length (D + θ) A M') : ∀ᶠ ψ in X.G.thin, ∀ I ≤ ball 0, Lies r.R.sites I →
      r'.size * b * (Y.gauss.mean fun y => dep θ I (sub (r.Z ψ.star y))) + r.R.unit * r'.R.unit * ψ.area * (2 * l - θ * b * (c + X.G.vol u) - 6 * c * e) ≤
        r.length (D + θ) (r'.pad g ψ A) (I • move g M') := by
  filter_upwards [r.thin, r'.thin, h.eventually_excess_top_joint_le ℓ le_rfl wide le, h.outside ℓ d p m m', Cell.tendsto_star_thin.eventually (h.symm.outside ℓ d p m' m)]
    with ψ t t' few out out' I i o
  have x := h.symm.le_window ℓ d p m' t.2 i o
  have y := h.le_window ℓ d p m t'.1 le_rfl (lies_ball ..)
  have a : sub (joint r r' g ψ A) ≤ r.kernel (D + θ) (r'.pad g ψ A) := (sub.mono inf_le_left).trans (r.null_le ..)
  have a' : sub (joint r r' g ψ A) ≤ move g (r'.kernel (D + θ) (r.pad g⁻¹ ψ.star A)) := by grw [← r'.null_le, move_sub]; exact sub.mono inf_le_right
  have j := sup_le m.le ((move_le_ball (g := g)).2 m'.le)
  have k : I • move g M' ≤ M ⊔ move g M' :=
    le_sup_of_le_right (smul_le_self i (Lies.apart o (Lies.copy (Set.union_comm .. ▸ m'.lies) h.fix) (h.off.union_right h.apart)))
  have deep := (twist_le _ p.le).trans j
  have second {P} (i : P ≤ ball 0) : dep (D + θ) P (move g (r'.kernel (D + θ) (r.pad g⁻¹ ψ.star A))) = r'.length (D + θ) (r.pad g⁻¹ ψ.star A) (move g⁻¹ P) := by
    rw [r'.length_eq (move_le_ball.2 i), ← dep_move g (move g⁻¹ P), move_move_inv]
  have z := dep_window (Θ := D + θ) p.le a a' k j
  rw [second (k.trans j), second deep, ← r.length_eq j, ← r.length_eq deep, ← r.length_eq (k.trans j), move_smul, move_twist, (move g⁻¹).map_sup,
    show move g⁻¹ (move g M') = M' by simp, sup_comm _ M'] at z
  simp only [dep_ball p.le, r'.excess_top_Z_eq_unit_mul_area t'.1, move_ball, ball_smul, twist_zero, mean_const, Cell.area_star, size, size'] at x y out out' ⊢
  have := r.R.unit_pos; have := r'.R.unit_pos; have := ψ.area_nonneg
  linear_combination x + y + z + out + out' + θ * few + ψ.area * (r'.R.unit * long + r.R.unit * long') +
    r.length_mono (θ := D + θ) (A := r'.pad g ψ A) (le_sup_left : M ≤ M ⊔ move g M')

end SteinbergForms.Canonical.PairedFactors.Pair
