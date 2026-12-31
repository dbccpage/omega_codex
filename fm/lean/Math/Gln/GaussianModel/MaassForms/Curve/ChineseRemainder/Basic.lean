import Gln.GaussianModel.MaassForms.Curve.Values
import Gln.GaussianModel.MaassForms.RichFields.SiteRelations

noncomputable section

namespace Maass.Curve.Remainder

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Function

variable {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {ι : Type} [Finite ι]

section Linear

variable {R : Set Site} {Y K : Ω'.Sub Unit} {V : Ω'.Sub ι}

theorem rk_inf_pow_step (y : On R Y) (k : On R K) (o : On Rᶜ V) (S : Ω'.Sub ι) :
    rk (S ⊓ Y.pow ι) ≤ rk (S ⊓ (Y ⊓ K).pow ι) + rk V * exc Y K + exc S (K.pow ι ⊔ V) := by
  have a := excess_triangle₄ (S ⊓ Y.pow ι) ((K.pow ι ⊔ V) ⊓ Y.pow ι) (K.pow ι)
  have b := rk_sup_add_inf (K.pow ι ⊔ V) (Y.pow ι)
  rw [show K.pow ι ⊔ V ⊔ Y.pow ι = V ⊔ (Y ⊔ K).pow ι by rw [Lin.Sub.pow_sup]; ac_rfl, rk_sup_pow (by sites), rk_pow] at b
  have c : rk (K.pow ι ⊔ V) = _ := sup_comm V _ ▸ rk_sup_pow (X := V) (Q := K) (by sites)
  grw [excess_inf_right_le, excess_eq_rank_sub_rank_inf₂ (S ⊓ _), excess_eq_rank_sub_rank_inf₂ (_ ⊓ Y.pow ι), inf_assoc, inf_assoc,
    inf_eq_right.2 (show Y.pow ι ⊓ K.pow ι ≤ K.pow ι ⊔ V from inf_le_right.trans le_sup_left), ← Lin.Sub.pow_inf, rk_pow] at a
  have d := congrArg ((Nat.card ι : ℝ) * ·) (rk_sup_add_inf Y K)
  rw [exc]; linarith

theorem rk_inf_pow_le {I : Type} {K : I → Ω'.Sub Unit} {r ε : ℝ} {S : Ω'.Sub ι} (k : ∀ i, On R (K i))
    (h : ∀ i, ∃ V, On Rᶜ V ∧ rk V ≤ r ∧ exc S ((K i).pow ι ⊔ V) ≤ ε) (s : Finset I) (y : On R Y) (z : Y ⊓ s.inf K = ⊥) :
    rk (S ⊓ Y.pow ι) ≤ r * rk Y + s.card * ε := by
  induction s using Finset.cons_induction generalizing Y with
  | empty => obtain rfl : Y = ⊥ := (by simpa using z); simp
  | cons i s n ih =>
    obtain ⟨V, o, l, e⟩ := h i
    grw [rk_inf_pow_step y (k i) o, ih ((On R).inf y (k i)) (by simpa [inf_assoc] using z), e, mul_le_mul_of_nonneg_right l (exc_nonneg ..), excess_eq_rank_sub_rank_inf₂]
    simp only [Finset.card_cons]; push_cast; linarith

theorem sup_inf_le {Z Z' : Ω'.Sub ι} (k : On R K) (z : On Rᶜ Z) (z' : On Rᶜ Z') : (K.pow ι ⊔ Z) ⊓ Z' ≤ K.pow ι ⊔ Z ⊓ Z' := by
  rw [sup_comm _ (Z ⊓ Z'), inf_sup_pow (by sites) (by sites), sup_comm]; exact inf_le_inf_left _ le_sup_left

end Linear

variable {C : Curve Ω G P} (v : C.Var) {T T' : Frame Ω G P} {E : Divisor G P}

def wide : Filter (Frame Ω G P) where
  sets := {s | ∃ (W : ℝ) (R : Set Site), R.Countable ∧ ∀ T ∈ v.frames, W ≤ T.width → Disjoint T.sites R → T ∈ s}
  univ_sets := ⟨0, ∅, by simp⟩
  sets_of_superset := fun ⟨W, R, c, h⟩ l => ⟨W, R, c, fun T m w d => l (h T m w d)⟩
  inter_sets := fun ⟨W, R, c, h⟩ ⟨W', R', c', h'⟩ => ⟨max W W', R ∪ R', c.union c', by simp_all⟩

instance : (wide v).NeBot := forall_mem_nonempty_iff_neBot.1 fun _ ⟨W, _, c, h⟩ => (v.exists_frame W c).imp fun T t => h T t.1 t.2.1.ge t.2.2

theorem wide_mem : ∀ᶠ T in wide v, T ∈ v.frames := ⟨0, ∅, by simp, fun _ m _ _ => m⟩
theorem wide_width (W : ℝ) : ∀ᶠ T in wide v, W ≤ T.width := ⟨W, ∅, by simp, fun _ _ w _ => w⟩
theorem wide_disjoint {R : Set Site} (c : R.Countable) : ∀ᶠ T in wide v, Disjoint T.sites R := ⟨0, R, c, fun _ _ _ d => d⟩
theorem wide_off (B : Ω.Sub ι) : ∀ᶠ T in wide v, On T.sitesᶜ B :=
  let ⟨_, c, o⟩ := exists_on B
  (wide_disjoint v c).mono fun _ => On.compl o

def remote : Filter P := far G P ⊓ 𝓟 {x | v.Rational x}

instance : (remote v).NeBot := frequently_iff_neBot.1 <| (Points.unbounded v.base).mono fun _ ⟨g, e⟩ => e ▸ v.rational_base.smul g

theorem remote_rational : ∀ᶠ x in remote v, v.Rational x := mem_inf_of_right (mem_principal_self _)
theorem remote_disjoint (ψ : Profile G) (E : Divisor G P) : ∀ᶠ x in remote v, Disjoint (ψ.about x) E :=
  mem_inf_of_left (Divisor.eventually_disjoint ψ E)

variable {v} (σ : PartialFieldEmb v.const Ω')

theorem exists_cells (ψ : Profile G) {p : P → Prop} (h : ∃ᶠ x in remote v, p x) :
    ∃ x : ℕ → P, (∀ n, v.Rational (x n) ∧ p (x n)) ∧ Pairwise fun m n => Disjoint (ψ.about (x m)) (ψ.about (x n)) :=
  Divisor.exists_disjoint_cells ψ (frequently_inf_principal.1 h)

theorem on_const {R} {X : Ω.Sub ι} (c : v.const X) (o : On R X) : On R (σ X) := σ.toPPoint.on c o

section Frame

variable (m : T ∈ v.frames)
include m

theorem on_K (d : v.Div E) : On T.sites (σ (T.K E)) := on_const σ (v.const_K m d) (T.on_K E)
theorem K_le (d : v.Div E) : σ (T.K E) ≤ σ (T.K 0) := σ.mono (v.const_K m d) (v.const_K_zero m) (T.K_le E)

theorem on_point (y : PPoint v.field Ω') (ψ : Profile G) : On T.sites (y (T.K (ψ.about v.pt))) := y.on (v.field_K m ψ) (T.on_K _)

theorem point_anti (y : PPoint v.field Ω') {ψ φ : Profile G} (l : φ ≤ ψ) : y (T.K (ψ.about v.pt)) ≤ y (T.K (φ.about v.pt)) :=
  y.mono (v.field_K m ψ) (v.field_K m φ) (T.K_anti (Divisor.about_mono l _))

theorem rk_point (y : PPoint v.field Ω') (ψ : Profile G) : rk (y (T.K (ψ.about v.pt))) = T.unit * max (T.width - ψ.mass) 0 := by
  rw [y.rk_eq (v.field_K m ψ), T.rk_K, Divisor.mass_about]

variable {σ} {y : PPoint v.field Ω'}

theorem point_zero (e : y.Extends σ) : y (T.K ((0 : Profile G).about v.pt)) = σ (T.K 0) := by rw [Divisor.about_zero, e.eq (v.const_K_zero m)]

theorem point_le (e : y.Extends σ) (ψ : Profile G) : y (T.K (ψ.about v.pt)) ≤ σ (T.K 0) := point_zero m e ▸ point_anti m y bot_le

theorem rk_inf_le {Y : Ω'.Sub Unit} {S : Ω'.Sub ι} {β : Profile G} {r ε : ℝ} {n : ℕ} (o : On T.sites Y) (l : Y ≤ σ (T.K 0)) (w : T.width ≤ n * β.mass)
    (h : ∃ᶠ x in remote v, ∃ V, On T.sitesᶜ V ∧ rk V ≤ r ∧ exc S ((σ (T.K (β.about x))).pow ι ⊔ V) ≤ ε) : rk (S ⊓ Y.pow ι) ≤ r * rk Y + n * ε := by
  obtain ⟨x, h, d⟩ := exists_cells β h
  have c i := v.const_K m ((h i).1.div β)
  have z : T.K (∑ i ∈ .range n, β.about (x i)) = ⊥ := T.K_eq_bot.2 (by simpa using w)
  rw [T.K_sum (d.set_pairwise _)] at z
  have := congrArg (fun X => σ X) z
  simp only [σ.map_inf (v.const_K_zero m) (Class.finsetInf _ fun i _ => c i), σ.map_finsetInf fun i _ => c i, σ.map_bot] at this
  simpa using rk_inf_pow_le (fun i => on_K σ m ((h i).1.div β)) (fun i => (h i).2) (.range n) o (bot_unique (this ▸ inf_le_inf_right _ l))

end Frame

variable [Complete Ω] [IsRich Ω] {σ} {y : PPoint v.field Ω'} {B : Ω.Sub ι}

def shift (g : G) (y : PPoint v.field Ω') : PPoint v.field Ω' := y.comp (v.tr g).toPPoint fun _ _ _ => v.field_tr g

theorem shift_apply (g : G) : shift g y B = y (v.tr g B) := rfl

theorem continuous_shift (y : PPoint v.field Ω') (b : v.field B) : Continuous fun g => shift g y B :=
  y.continuous (fun g => v.field_tr g b) (v.continuous_val b v.pt)

def Same (g : G) (y : PPoint v.field Ω') (g' : G) (y' : PPoint v.field Ω') : Prop :=
  ∀ (ι : Type) [Finite ι] (A : Ω.Sub ι), v.field A → shift g y A = shift g' y' A

def Away (ψ : Profile G) (y : PPoint v.field Ω') (ψ' : Profile G) (y' : PPoint v.field Ω') : Prop := ∀ g g', 0 < ψ g → 0 < ψ' g' → ¬Same g y g' y'

theorem Away.symm {ψ ψ' y'} (h : Away ψ y ψ' y') : Away ψ' y' ψ y := fun g g' p p' s => h g' g p' p fun ι _ A a => (s ι A a).symm

theorem thin_layer (b : v.field B) {ε : ℝ} (p : 0 < ε) : ∀ᶠ α in thin G, ∀ T ∈ v.frames, On T.sitesᶜ B → ∀ E x,
    exc (v.Γ T B ⊓ (T.K E).pow ι) ((T.K (E + α.about x)).pow ι ⊔ v.val x B) ≤ ε * α.mass * T.unit := by
  filter_upwards [v.jets_Γ_val_sub b p] with α h T m o E x
  exact (excess_mono₃ le_rfl (sup_le_sup_left inf_le_left _)).trans ((div_le_iff₀ T.unit_pos).1 (h T m o E x))

theorem thin_cell (b : v.field B) {ε : ℝ} (p : 0 < ε) : ∀ᶠ α in thin G, ∀ T ∈ v.frames, On T.sitesᶜ B → ∀ x,
    exc (v.Γ T B) ((T.K (α.about x)).pow ι ⊔ v.val x B) ≤ ε * α.mass * T.unit :=
  (thin_layer b p).mono fun α h T m o x => by simpa [inf_eq_left.2 (v.Γ_le T B)] using h T m o 0 x

theorem excess_cell (σ : PartialFieldEmb v.const Ω') (m : T ∈ v.frames) (b : v.field B) {x} (r : v.Rational x) (α : Profile G) :
    exc (σ (v.Γ T B)) ((σ (T.K (α.about x))).pow ι ⊔ σ (v.val x B)) = exc (v.Γ T B) ((T.K (α.about x)).pow ι ⊔ v.val x B) := by
  have k := v.const_K m (r.div α)
  have c := v.const_val r b
  rw [← σ.map_pow k, ← σ.map_sup (Class.pow _ k) c, σ.exc_apply_apply (v.const_Γ T B) (Class.sup _ (Class.pow _ k) c)]

end Maass.Curve.Remainder
