import Gln.GaussianModel.MaassForms.Line.Diagonals.BivariatePolynomials
import Gln.GaussianModel.MaassForms.Line.Sites.VanishingOrders
import Gln.GaussianModel.MaassForms.AdicConstants.Calculus
import Gln.GaussianModel.MaassForms.Curve.Frames

noncomputable section
namespace Maass.Line.Diagonals
open GaussianFoundations Adic Filter Topology Polynomial Module Function Matrix
open Fintype (card)
open scoped Kronecker
variable {ℓ : ℕ} [Fact ℓ.Prime] {σ : Scale} {r : σ → ℤ}

section
variable {d d' : σ → ℕ} {w w' : ℝ}

variable (ℓ) in
def vol (r : σ → ℤ) (i : σ) : ℝ := (ℓ : ℝ) ^ (2 * r i) * σ.N i

theorem vol_pos (i) : 0 < vol ℓ r i := mul_pos (zpow_pos prime_pos _) (Nat.cast_pos.2 (σ.N_pos i))

variable (ℓ) in
def HasMass (r : σ → ℤ) (d : σ → ℕ) (w : ℝ) : Prop := Tendsto (fun i => d i / vol ℓ r i) σ.𝒰 (𝓝 w)

namespace HasMass
theorem nonneg (h : HasMass ℓ r d w) : 0 ≤ w := ge_of_tendsto' h fun i => div_nonneg (by simp) (vol_pos i).le

theorem add (h : HasMass ℓ r d w) (h' : HasMass ℓ r d' w') : HasMass ℓ r (fun i => d i + d' i) (w + w') := by
  simpa [HasMass, add_div] using Tendsto.add h h'

theorem min (h : HasMass ℓ r d w) (h' : HasMass ℓ r d' w') : HasMass ℓ r (fun i => min (d i) (d' i)) (min w w') := by
  simpa [HasMass, min_div_div_right (vol_pos _).le] using Tendsto.min h h'

theorem sub (h : HasMass ℓ r d w) (h' : HasMass ℓ r d' w') : HasMass ℓ r (fun i => d i - d' i) (max (w - w') 0) := by
  rw [show max (w - w') 0 = w - Min.min w w' by grind]
  exact (Tendsto.sub h (h.min h')).congr fun i => by rw [← sub_div, ← Nat.cast_sub (min_le_left ..), tsub_min]

theorem const (t : Tendsto r σ.𝒰 atTop) (n : ℕ) : HasMass ℓ r (fun _ => n) 0 :=
  tendsto_const_nhds.div_atTop (tendsto_atTop_mono' _ ((t.eventually_ge_atTop 0).mono fun _ h =>
    le_mul_of_one_le_left (by simp) (one_le_zpow₀ one_lt_prime.le (by omega))) σ.tendsto_cast)

theorem orders (t : Tendsto r σ.𝒰 atTop) (g : σ → Shift ℓ) (D : Div ℓ) : HasMass ℓ r (fun i => (orders (r i) (σ.N i) (g i • D)).degree) D.mass :=
  tendsto_degree_orders_smul t g D

theorem eventually_le (h : HasMass ℓ r d w) (l : w < w') : ∀ᶠ i in σ.𝒰, d i ≤ w' * vol ℓ r i :=
  (Tendsto.eventually_le_const l h).mono fun i => (div_le_iff₀ (vol_pos i)).1

variable (ℓ) in
theorem «exists» (t : Tendsto r σ.𝒰 atTop) (p : 0 ≤ w) : ∃ d, HasMass ℓ r d w :=
  let ⟨α, e, _⟩ := Divisor.exists_disjoint (0 : Div ℓ) 0 p
  ⟨_, e ▸ α.mass_about (0 : Plane ℓ) ▸ orders t 1 (α.about 0)⟩
end HasMass
end

variable {E : Type} [NontriviallyNormedField E] [IsUltrametricDist E] [CharZero E] {F : Quadratic ℓ E} {k : Lin} [Tensor k] [Complete k] {𝒜 : Adic σ E k}

theorem multiples_eq {H : E[X]} (u : H.Monic) (d) : multiples H d = (degreeLT E (d - H.natDegree)).map (.mulLeft E H) := by
  have (g : E[X]) : (H * g).degree < (d : ℕ) ↔ g.degree < (d - H.natDegree : ℕ) := by
    obtain rfl | z := eq_or_ne g 0
    · simp
    rw [← natDegree_lt_iff_degree_lt z, ← natDegree_lt_iff_degree_lt (mul_ne_zero u.ne_zero z), u.natDegree_mul' z]; omega
  ext; simp only [mem_multiples, Submodule.mem_map, mem_degreeLT, ← this, dvd_def, LinearMap.mulLeft_apply]; grind

@[simp] theorem finrank_degreeLT (d) : finrank E (degreeLT E d) = d := by simpa using (degreeLTEquiv E d).finrank_eq

theorem finrank_multiples {H : E[X]} (u : H.Monic) (d) : finrank E (multiples H d) = d - H.natDegree := by
  rw [multiples_eq u, ← (Submodule.equivMapOfInjective (.mulLeft E H) (mul_right_injective₀ u.ne_zero) _).finrank_eq, finrank_degreeLT]

theorem finrank_comap {V W : Type} [AddCommGroup V] [AddCommGroup W] [Module E V] [Module E W] {f : V →ₗ[E] W} (i : Injective f) {M} (l : M ≤ f.range) :
    finrank E (M.comap f) = finrank E M := by
  rw [(Submodule.equivMapOfInjective f i _).finrank_eq, Submodule.map_comap_eq_self l]

scoped infix:70 " ⊠ " => tens (ζ _) (ζ' _)

section
variable (B B' : Coords σ E) (i : σ)

open Classical in
def poly₂ : (B.ι i × B'.ι i → E) →ₗ[E] E[X][X] :=
  Fintype.linearCombination E fun u => aeval (ζ E) (B.poly i (Pi.single u.1 1)) * aeval (ζ' E) (B'.poly i (Pi.single u.2 1))

theorem poly₂_mul (x : B.ι i → E) (y : B'.ι i → E) :
    poly₂ B B' i (fun u => x u.1 * y u.2) = aeval (ζ E) (B.poly i x) * aeval (ζ' E) (B'.poly i y) := by
  classical
  conv_rhs => rw [pi_eq_sum_univ' x, pi_eq_sum_univ' y]
  simp only [poly₂, Fintype.linearCombination_apply, map_sum, map_smul, Finset.sum_mul_sum, smul_mul_smul_comm, Fintype.sum_prod_type]

theorem tens_le_range : (B.poly i).range ⊠ (B'.poly i).range ≤ (poly₂ B B' i).range :=
  tens_le.2 (by rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩; exact ⟨_, poly₂_mul ..⟩)

theorem poly₂_injective : Injective (poly₂ B B' i) := by
  have a := Submodule.finrank_mono (tens_le_range B B' i)
  have b := (poly₂ B B' i).finrank_range_add_finrank_ker
  rw [(axes E).finrank_tens, LinearMap.finrank_range_of_inj (B.injective i), LinearMap.finrank_range_of_inj (B'.injective i)] at a
  rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
  simp only [finrank_fintype_fun_eq_card, Fintype.card_prod] at a b; omega

variable {B B' i} in
theorem isProj_tens {Y Y' p p'} (h : IsProj Y p) (h' : IsProj Y' p') :
    IsProj ((Y.map (B.poly i) ⊠ Y'.map (B'.poly i)).comap (poly₂ B B' i)) (p ⊗ₖ p') := by
  classical
  refine ⟨fun u v => by grw [kroneckerMap_apply, norm_mul, h.norm_le, h'.norm_le, one_mul], fun x => ?_, fun x m => ?_⟩
  · rw [mulVec_eq_sum]
    refine sum_mem fun u _ => ?_
    rw [op_smul_eq_smul]; apply Submodule.smul_mem
    have := poly₂_mul B B' i _ _ ▸ mem_tens (x := ζ E) (y := ζ' E) (Submodule.mem_map_of_mem (f := B.poly i) (h.mem (Pi.single u.1 1)))
      (Submodule.mem_map_of_mem (f := B'.poly i) (h'.mem (Pi.single u.2 1)))
    rwa [mulVec_single_one, mulVec_single_one] at this
  obtain ⟨y, a, e⟩ := (tens_le (M := (LinearMap.eqLocus (p ⊗ₖ p').mulVecLin .id).map (poly₂ B B' i))).2 (by
    rintro _ ⟨x, a, rfl⟩ _ ⟨y, b, rfl⟩
    refine ⟨_, funext fun u => ?_, poly₂_mul ..⟩
    conv_rhs => rw [← h.fix x a, ← h'.fix y b]
    simp [mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_mul_sum, mul_mul_mul_comm (p _ _) (x _)]) (show _ ∈ Y.map (B.poly i) ⊠ Y'.map (B'.poly i) from m)
  exact poly₂_injective B B' i e ▸ a
end

variable {T T' : Frame k (Shift ℓ) (Plane ℓ)} {A B D D' : Div ℓ}

theorem tendsto_unit {B g d} (h : Reduces F 𝒜 B r g d T) (p : 0 < T.width) :
    Tendsto (fun i => rk (𝒜.top B.chart) * vol ℓ r i / card (B.ι i)) σ.𝒰 (𝓝 T.unit) := by
  have t := 𝒜.tendsto_sub B.chart fun i => (degreeLT E (d i)).comap (B.poly i)
  have e := h.K_eq 0
  simp only [smul_zero, orders_zero, Quadratic.zeros_zero, multiples_one, Coords.red] at e
  rw [← e, T.rk_K_of_le (by simp [p.le]), Divisor.mass_zero, sub_zero] at t
  refine (mul_div_cancel_right₀ T.unit p.ne' ▸ t.div h.tendsto p.ne').congr' ?_
  filter_upwards [h.le_range, h.tendsto.eventually_ne p.ne'] with i l n
  have := (div_ne_zero_iff.1 n).1
  rw [Pi.div_apply, finrank_comap (B.injective i) l, finrank_degreeLT, vol]; field_simp

variable (F r) in
def eqn (g : σ → Shift ℓ) (D : Div ℓ) (i : σ) : E[X] := F.zeros (orders (r i) (σ.N i) (g i • D))

@[simp] theorem eqn_zero (g i) : eqn r F g 0 i = 1 := by simp [eqn]
theorem monic_eqn {g i} : (eqn r F g D i).Monic := F.monic_zeros _
theorem eqn_dvd {g i} (l : D ≤ D') : eqn r F g D i ∣ eqn r F g D' i := F.zeros_dvd_zeros.2 (orders_mono le_rfl fun _ => l _)

theorem eqn_mul_dvd {g i} : eqn r F g D i * eqn r F g D' i ∣ eqn r F g (D + D') i := by
  simpa only [eqn, ← F.zeros_add, F.zeros_dvd_zeros, smul_add] using add_orders_le

variable (F) in
theorem HasMass.eqn (t : Tendsto r σ.𝒰 atTop) (g) (D : Div ℓ) : HasMass ℓ r (fun i => (eqn r F g D i).natDegree) D.mass := by
  simpa only [Diagonals.eqn, F.natDegree_zeros] using .orders t g D

variable (F 𝒜 r T T') in
structure Pair where
  {B B' : Coords σ E}
  {g g' : σ → Shift ℓ}
  {d d' : σ → ℕ}
  left : Reduces F 𝒜 B r g d T
  right : Reduces F 𝒜 B' r g' d' T'
  disjoint : Disjoint T.sites T'.sites
  level : Tendsto r σ.𝒰 atTop
  pos : 0 < T.width
  pos' : 0 < T'.width

namespace Pair
variable (P : Pair r F 𝒜 T T') {M M' : σ → Submodule E E[X][X]} {Y Y' : σ → Submodule E E[X]}

theorem apart : Disjoint P.B.chart.sites P.B'.chart.sites := by simpa [P.left.sites, P.right.sites] using P.disjoint
theorem mass : HasMass ℓ r P.d T.width := P.left.tendsto
theorem mass' : HasMass ℓ r P.d' T'.width := P.right.tendsto

def red (M : σ → Submodule E E[X][X]) : k.Sub Unit := 𝒜.sub (P.B.chart.tens P.B'.chart P.apart) fun i => (M i).comap (poly₂ P.B P.B' i)

theorem red_mono (l : ∀ᶠ i in σ.𝒰, M i ≤ M' i) : P.red M ≤ P.red M' := 𝒜.sub_mono _ (l.mono fun _ => Submodule.comap_mono)

theorem red_tens (l : ∀ᶠ i in σ.𝒰, Y i ≤ degreeLT E (P.d i)) (l' : ∀ᶠ i in σ.𝒰, Y' i ≤ degreeLT E (P.d' i)) :
    (P.red fun i => Y i ⊠ Y' i) = P.B.red 𝒜 Y ⊓ P.B'.red 𝒜 Y' := by
  classical
  obtain ⟨p, h⟩ := exists_isProj fun i => (Y i).comap (P.B.poly i)
  obtain ⟨p', h'⟩ := exists_isProj fun i => (Y' i).comap (P.B'.poly i)
  trans P.red fun i => ((Y i).comap (P.B.poly i)).map (P.B.poly i) ⊠ ((Y' i).comap (P.B'.poly i)).map (P.B'.poly i)
  · apply le_antisymm <;> apply P.red_mono <;> filter_upwards [P.left.le_range, P.right.le_range, l, l'] with i a b l l' <;>
      rw [Submodule.map_comap_eq_self (l.trans a), Submodule.map_comap_eq_self (l'.trans b)]
  rw [red, 𝒜.sub_eq _ fun i => isProj_tens (h i) (h' i), 𝒜.op_kronecker _ _ _ (bounded_proj h) (bounded_proj h'), Coords.red, 𝒜.sub_eq _ h,
    Coords.red, ← image_of_indep (On.indep (on_op ..) (on_sub ..) (by simpa using P.apart)), 𝒜.sub_eq _ h']
  exact Lin.Map.image_comp ..

abbrev rect (D D' : Div ℓ) (i : σ) : Submodule E E[X][X] := multiples (eqn r F P.g D i) (P.d i) ⊠ multiples (eqn r F P.g' D' i) (P.d' i)

theorem rect_anti (l : D ≤ A) (l' : D' ≤ B) (i) : P.rect A B i ≤ P.rect D D' i :=
  tens_mono (multiples_mono (eqn_dvd l) le_rfl) (multiples_mono (eqn_dvd l') le_rfl)

theorem rect_le (A B i) : P.rect A B i ≤ P.rect 0 0 i := P.rect_anti bot_le bot_le i
theorem rect_zero (i) : P.rect 0 0 i = degreeLT E (P.d i) ⊠ degreeLT E (P.d' i) := by simp [rect]

theorem red_rect (D D') : P.red (P.rect D D') = T.K D ⊓ T'.K D' := by
  rw [P.left.K_eq, P.right.K_eq]; exact P.red_tens (.of_forall fun _ => inf_le_left) (.of_forall fun _ => inf_le_left)

theorem tendsto (l : ∀ i, M i ≤ P.rect 0 0 i) :
    Tendsto (fun i => finrank E (M i) / vol ℓ r i ^ 2) σ.𝒰 (𝓝 (rk (P.red M) / (T.unit * T'.unit))) := by
  have u := (tendsto_unit P.left P.pos).mul (tendsto_unit P.right P.pos')
  have p := (mul_pos T.unit_pos T'.unit_pos).ne'
  refine ((𝒜.tendsto_sub _ _).div u p).congr' ?_
  filter_upwards [P.left.le_range, P.right.le_range, u.eventually_ne p] with i a b n
  rw [Pi.div_apply, finrank_comap (poly₂_injective ..) (by grw [l, rect_zero, a, b, tens_le_range]), top_tens,
    (On.indep (on_top ..) (on_top ..) (by simpa using P.apart)).rk_inf, Fintype.card_prod, Nat.cast_mul]
  simp only [mul_ne_zero_iff, div_ne_zero_iff] at n
  obtain ⟨⟨⟨_, _⟩, _⟩, ⟨_, _⟩, _⟩ := n
  field_simp

theorem sup_le_red : P.red M ⊔ P.red M' ≤ P.red fun i => M i ⊔ M' i := sup_le (P.red_mono (by simp)) (P.red_mono (by simp))

theorem red_sup (l : ∀ i, M i ≤ P.rect 0 0 i) (l' : ∀ i, M' i ≤ P.rect 0 0 i) (h : P.red M ⊓ P.red M' ≤ P.red fun i => M i ⊓ M' i) :
    (P.red fun i => M i ⊔ M' i) = P.red M ⊔ P.red M' := by
  refine (eq_of_le_of_rk_le P.sup_le_red ?_).symm
  have := tendsto_nhds_unique ((P.tendsto l).add (P.tendsto l'))
    (((P.tendsto fun i => sup_le (l i) (l' i)).add (P.tendsto fun i => (inf_le_left (b := M' i)).trans (l i))).congr fun i => by
      have := Submodule.finiteDimensional_of_le (l i)
      have := Submodule.finiteDimensional_of_le (l' i)
      rw [← add_div, ← add_div, ← Nat.cast_add, Submodule.finrank_sup_add_finrank_inf_eq, Nat.cast_add])
  rw [← add_div, ← add_div, div_left_inj' (mul_pos T.unit_pos T'.unit_pos).ne'] at this
  linarith [rk_mono h, rk_sup_add_inf (P.red M) (P.red M')]

theorem red_box (l : D ≤ A) (l' : D' ≤ B) : (P.red fun i => P.rect A D' i ⊔ P.rect D B i) = T.K A ⊓ T'.K D' ⊔ T.K D ⊓ T'.K B := by
  rw [P.red_sup (P.rect_le _ _) (P.rect_le _ _), red_rect, red_rect]
  refine le_trans ?_ (P.red_mono (.of_forall fun i => le_inf (P.rect_anti le_rfl l' i) (P.rect_anti l le_rfl i)))
  rw [red_rect, red_rect, red_rect]; order

theorem tendsto_mul {d d' w w'} (h : HasMass ℓ r d w) (h' : HasMass ℓ r d' w') : Tendsto (fun i => (d i * d' i : ℕ) / vol ℓ r i ^ 2) σ.𝒰 (𝓝 (w * w')) :=
  (Tendsto.mul h h').congr fun i => by push_cast; ring

theorem rk_red {d d' w w'} (l : ∀ i, M i ≤ P.rect 0 0 i) (h : HasMass ℓ r d w) (h' : HasMass ℓ r d' w') (e : ∀ i, finrank E (M i) = d i * d' i) :
    rk (P.red M) = T.unit * T'.unit * (w * w') := by
  rw [tendsto_nhds_unique (tendsto_mul h h') (by simpa only [e] using P.tendsto l), mul_div_cancel₀ _ (mul_pos T.unit_pos T'.unit_pos).ne']

theorem excess_reduction_le_mul {d d' w w'} (l : ∀ i, M i ≤ P.rect 0 0 i) (h : HasMass ℓ r d w) (h' : HasMass ℓ r d' w')
    (e : ∀ i, finrank E (M i) ≤ d i * d' i + finrank E ↥(M i ⊓ M' i)) : exc (P.red M) (P.red M') ≤ T.unit * T'.unit * (w * w') := by
  have := le_of_tendsto_of_tendsto' (P.tendsto l) ((tendsto_mul h h').add (P.tendsto fun i => (inf_le_left (b := M' i)).trans (l i)))
    fun i => by grw [e, Nat.cast_add, add_div]
  rw [← sub_le_iff_le_add, ← sub_div, div_le_iff₀' (mul_pos T.unit_pos T'.unit_pos), ← excess_of_ge₂ (P.red_mono (by simp))] at this
  exact (excess_mono₃ le_rfl (P.red_mono (by simp))).trans this

end Pair
end Maass.Line.Diagonals
