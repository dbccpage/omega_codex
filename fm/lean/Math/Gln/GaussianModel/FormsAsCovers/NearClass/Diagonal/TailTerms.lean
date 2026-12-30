import Gln.GaussianModel.FormsAsCovers.NearClass.Diagonal.ConstantExtension
import Gln.GaussianModel.FormsAsCovers.NearClass.Matrices.ExactSections
import Gln.GaussianModel.AllRanks.Volume.FiniteOperatorSets

noncomputable section
namespace FormsAsCovers.Near.Diagonal
open GaussianFoundations.Laurent QuaternionForms Filter Topology Grand Grand.Variety Set MulOpposite
open Submodule (span subset_span)
open scoped Pointwise
variable {K F G E : Type} [OpField K] [OpField F] [Consts K F] [AddCommGroup G] [PartialOrder G] [AddCommGroup E] [Module ℚ E] {d : ℕ}
  (X : Variety K E d) {D D' : Val E → ℝ} {U : Set (Set X.F)} {Λ : ℝ}

theorem eventually_near (h : U ∈ X.sections D) : ∃ ε > 0, ∀ᶠ N in X.sections D, ∀ (g : 𝔖) ⦃M : Set X.F⦄ ⦃y⦄, M.Finite → ‖y‖ ≤ ε →
    (∀ s ∈ M, g • s ∈ span Kᵐᵒᵖ N ⊔ ideal K y) → M ∈ U := by
  obtain ⟨t, p, ε, q, basis⟩ := X.exists_basis h
  refine ⟨_, half_pos q, ((X.tendsto_sections.1 tendsto_id).2 t p _ (half_pos q)).mono fun N k g M y f small m => basis M f (k.mono fun i k => ?_)⟩
  rw [Pads.defect, ← excess_tens_copy g]
  refine (excess_triangle ..).trans ((add_le_add (excess_le_norm (y := ev y) (tens_subset.2 ?_)) k).trans (by rw [norm_hom]; linarith))
  rintro _ ⟨s, n, rfl⟩ z mem
  obtain ⟨a, ma, _, ⟨b, rfl⟩, e⟩ := Submodule.mem_sup.1 (m s n)
  exact Submodule.mem_sup.2 ⟨_, ev_mul_mem (fun _ k => subset_span (mul_mem_tens k mem)) ma, _, ⟨ev b * od z, rfl⟩, by simp [← e, add_mul, mul_assoc]⟩

theorem eventually_lmul (h : U ∈ X.sections (D + D')) : ∃ V ∈ X.sections D, ∀ᶠ N in X.sections D', ∀ ⦃s⦄, {s} ∈ V → (s * ·) '' N ∈ U := by
  obtain ⟨t, p, ε, q, basis⟩ := X.exists_basis h
  refine ⟨_, X.eventually_excess D (D' + t • X.H + (t / 2) • X.H) (half_pos p) (half_pos q), ?_⟩
  filter_upwards [X.eventually_finite D', X.eventually_excess D' (t • X.H) (half_pos p) (half_pos q)] with N f a s b
  refine basis _ (f.image _) ((a.and b).mono fun i ⟨a, b⟩ => ?_)
  rw [show D + (D' + t • X.H + (t / 2) • X.H) + (t / 2) • X.H = D + D' + (2 * t) • X.H by module] at b
  have e (A : Set X.F) : tens ((s * ·) '' N) A = (ev s * ·) '' tens N A := by simp only [tens_eq, image2_image_left, image_image2, map_mul, mul_assoc]
  rw [tens_eq {s}, image2_singleton_left, ← image_image (ev s * ·) od] at b
  rw [Pads.defect, e]
  exact (excess_triangle ..).trans ((add_le_add ((excess_lmul (ev s) ..).trans a) b).trans (add_halves _).le)

theorem eventually_inv (h : U ∈ X.sections 0) : ∀ᶠ N in X.sections 0, ∀ ⦃σ : X.Fˣ⦄, N = {σ.1} → {(σ⁻¹).1} ∈ U := by
  obtain ⟨t, p, ε, q, basis⟩ := X.exists_basis h
  by_contra! k
  obtain ⟨N, lim, k⟩ := exists_seq_forall_of_frequently k
  choose σ e bad using k
  have m := X.mk_mem (s := (σ ·)) (funext e ▸ lim.mono_left Nat.hyperfilter_le_atTop)
  have inv : UltraPower.mk late (fun n => ((σ n)⁻¹).1) * .mk late (σ · |>.1) = 1 := by rw [← map_mul, ← map_one (UltraPower.mk late)]; congr 1; ext; simp
  obtain ⟨n, l⟩ := (X.axioms.eventually_excess (s := fun n => ((σ n)⁻¹).1) (D := t • X.H) (D' := 0 + (2 * t) • X.H) (ε := ε) (by
    refine (((Rk.map_left ..).trans_le (Rk.mono (X.space_le_Γ _) ?_)).trans (X.axioms.Rk_map_le ((Pi.isUnit_iff.2 (σ · |>.isUnit)).map _) m _)).trans_lt (by simpa)
    rintro _ ⟨ξ, i, rfl⟩
    exact X.Γ_le_space (D := t • X.H) p (fun G => by dsimp; linarith) (by simpa [← mul_smul, inv]))).exists
  exact bad n (basis _ (finite_singleton _) l)

theorem eventually_range (h : U ∈ X.sections D) (n : ℕ) : ∃ V ∈ X.sections D, ∀ ⦃u : Fin n → X.F⦄, (∀ r, {u r} ∈ V) → range u ∈ U := by
  obtain ⟨t, p, ε, q, basis⟩ := X.exists_basis h
  obtain ⟨δ, z, small⟩ := exists_pos_mul_lt q n
  refine ⟨_, (X.tendsto_sections.1 tendsto_id).2 t p δ z, fun u k => basis _ (finite_range u) ((eventually_all.2 k).mono fun i k => ?_)⟩
  rw [Pads.defect, ← iUnion_singleton_eq_range, tens_eq, image2_iUnion_left]; simp only [← tens_eq]
  exact (excess_iUnion ..).trans ((Finset.sum_le_sum fun r _ => k r).trans (by simpa using small.le))

theorem exists_cancel (h : U ∈ X.sections D) : ∃ ε > 0, ∃ V ∈ X.sections 0, ∃ W ∈ X.sections D, ∀ A ∈ V, ∀ B ∈ W, ∀ σ ∈ span Kᵐᵒᵖ A, ∀ (g : 𝔖) ⦃N : Set X.F⦄ ⦃y⦄,
    N.Finite → 1 - ε ≤ ‖σ‖ → ‖y‖ ≤ ε → (∀ s ∈ N, σ * g • s ∈ span Kᵐᵒᵖ B ⊔ ideal K y) → N ∈ U := by
  obtain ⟨V, v, mul⟩ := eventually_lmul X (D := 0) ((zero_add D).symm ▸ X.eventually_span h)
  obtain ⟨ε, p, a⟩ := eventually_near X (eventually_inv X v)
  obtain ⟨δ, q, b⟩ := eventually_near X mul
  refine ⟨min ε (δ / 2), by positivity, _, a, _, b, fun A a B b σ m g N y f big small k => ?_⟩
  obtain ⟨c, l, τ, e⟩ := exists_isUnit_add (K := K) σ
  obtain ⟨w, wy, wc, nw⟩ := exists_ideal_sup (K := K) y (emb K X.F c)
  rw [OpHom.rank_map] at nw
  refine b 1 (f.image (τ.1 * g • ·)) (y := w) (by grind) (forall_mem_image.2 fun s n => ?_)
    (a 1 (finite_singleton τ.1) (y := emb K X.F c) (by rw [OpHom.rank_map]; grind) (by simpa [e] using Submodule.add_mem_sup m (mem_ideal.2 dvd_rfl)) rfl) g N f
    (image_subset_iff.2 fun s n => subset_span ⟨_, ⟨s, n, rfl⟩, by simp⟩)
  rw [one_smul, e, add_mul]
  exact add_mem (sup_le_sup_left wy _ (k s n)) (Submodule.mem_sup_right (wc ⟨_, rfl⟩))

theorem excess_copies {n : ℕ} {P : K} {x : F} (B : Cells.Copies n P) (e : emb K F P * x = x) (p : 0 < Λ) : n * excess K Λ {x} ∅ ≤ excess K Λ (range (emb K F <| B.a ·) * {x}) ∅ := by
  classical
  suffices ∀ s : Finset (Fin n), s.card * Volume.tail K Λ {x} ≤ Volume.tail K Λ (s.image (fun j => emb K F (B.a j) * x)) by
    simpa [Volume.tail, ← range_comp'] using this .univ
  intro s
  induction s using Finset.induction with
  | empty => simp [Volume.tail]
  | insert j s m ih =>
    have mul (l) : emb K F (B.b j) * (emb K F (B.a l) * x) = if j = l then x else 0 := by rw [← mul_assoc, ← map_mul, B.mul]; split_ifs <;> simp [e]
    rw [Finset.card_insert_of_notMem m, Finset.image_insert]
    have zero : Volume.sp K (s.image fun j => emb K F (B.a j) * x) ≤ (lmul K (emb K F (B.b j))).ker := Submodule.span_le.2 (by simp [subset_def, mul]; grind)
    generalize s.image (fun j => emb K F (B.a j) * x) = S at *
    refine Volume.le_tail p fun y => ?_
    obtain ⟨i, dvd, rank⟩ := Volume.exists_exact (emb K F (B.b j)) y
    suffices Volume.corank K {x} (ideal K (emb K F (B.b j) * y)) + Volume.corank K S (ideal K i) ≤ Volume.corank K (insert (emb K F (B.a j) * x) S) (ideal K y) by
      grw [← this, add_div]; push_cast; linarith [Volume.tail_le (K := K) p {x} (emb K F (B.b j) * y), Volume.tail_le (K := K) p S i]
    simp only [Volume.corank]
    rw [← ENNReal.toReal_add Volume.Rk_finsetSpan_ne_top Volume.Rk_finsetSpan_ne_top]
    refine ENNReal.toReal_mono Volume.Rk_finsetSpan_ne_top ?_
    rw [show Volume.sp K (insert (emb K F (B.a j) * x) S) = span Kᵐᵒᵖ {emb K F (B.a j) * x} ⊔ Volume.sp K S by simp [Volume.sp, Submodule.span_insert], sup_comm,
      Rk.sup_left]
    conv_rhs => rw [add_comm]
    gcongr ?_ + ?_
    · rw [show Volume.sp K {x} = (span Kᵐᵒᵖ {emb K F (B.a j) * x}).map (lmul K (emb K F (B.b j))) by simp [Volume.sp, Submodule.map_span, mul], Rk.map_left]
      exact Rk.anti_right (sup_le (zero.trans (LinearMap.ker_le_comap _)) fun _ k => mul_dvd_mul_left _ k)
    · rw [← Rk.self_inf _ (ideal K y)]
      exact Rk.anti_right fun z k => (dvd z).2 ⟨k.2, zero k.1⟩

variable (C : Cells K F G) (φ : F →ₒ X.F) (deg : G → Val E → ℝ)

def Sums (t : G) (U : Set (Set X.F)) : Prop := ∀ᶠ i in C.thin, ∀ ⦃n : ℕ⦄ (a : Fin n → K), n * ‖C.p i‖ ≤ 1 → (range fun l => φ (emb K F (a l) * C.pad i t)) ∈ U

def Spanned : Prop := ∀ ⦃w⦄, C.V w ≠ 0 → w ≤ C.top → ∀ U ∈ X.sections 0, ∃ t ≤ C.top, C.V t ≠ 0 ∧ Sums X C φ t U ∧
  ∀ δ > 0, ∃ n, ∀ V ∈ X.sections (deg w), Spans C n δ (fun u => ∀ g : 𝔖, {φ (g • u)} ∈ V) w t

variable {X C φ deg}

theorem movable_all {P : F → Prop} : Movable C fun u => ∀ g : 𝔖, P (g • u) := fun _ h _ _ _ => mul_smul (α := 𝔖) (β := F) .. ▸ h _

variable (const : ∀ a, φ (emb K F a) = emb K X.F a)
include const

theorem Spanned.most (h : Spanned X C φ deg) {w} (n : C.V w ≠ 0) (l : w ≤ C.top) {V} (v : V ∈ X.sections 0) (m : U ∈ X.sections (deg w)) :
    ∃ t ≤ C.top, C.V t ≠ 0 ∧ Sums X C φ t V ∧ ∀ δ > 0, ∃ (x : C.ι → F) (T : Set GaussianFoundations.Site), T.Countable ∧ C.S ⊆ Tᶜ ∧ Lies (C.g '' C.S)ᶜ x ∧ Low C δ (pad C (w + t) - x) ∧
      ∀ᶠ i in C.thin, ∀ ⦃n : ℕ⦄ (a : Fin n → K), Lies Tᶜ a → n * ‖C.p i‖ ≤ 1 → (range fun l => φ (emb K F (a l) * x i)) ∈ U := by
  classical
  obtain ⟨P, p, Q, q, tens⟩ := eventually_prod_iff.1 ((X.tendsto_tens (D := deg w) (D' := 0)).eventually ((add_zero (deg w)).symm ▸ X.eventually_span m))
  obtain ⟨t, top, ne, sums, k⟩ := h n l _ (inter_mem v q)
  refine ⟨t, top, ne, sums.mono fun _ k _ a l => (k a l).1, fun δ z => ?_⟩
  obtain ⟨n, k⟩ := k δ z
  obtain ⟨W, mem, union⟩ := eventually_range X p n
  obtain ⟨u, γ, ou, oγ, kind, low⟩ := (k W mem).off (movable_all (P := ({φ ·} ∈ W))) (C.countable.image _) C.disjoint
  obtain ⟨T, sub, c, on⟩ := (lies_pi.2 (kind · |>.1)).exists_countable
  rw [subset_compl_comm] at sub
  have := first_off (C := C)
  refine ⟨_, T, c, sub, by sited, low, sums.mono fun i k m a o l => ?_⟩
  have apart (r j) : u r ⫫ emb K F (a j) * C.pad i t := ⟨T, on.apply r, lies_mul (lies_emb (o.apply j)) ((C.lies_pad ..).mono sub)⟩
  obtain ⟨g, ev, od⟩ := Volume.Sep.exists_halves (S := Finset.univ.image (φ <| u ·)) (T := Finset.univ.image fun j => φ (emb K F (a j) * C.pad i t))
    (by simp only [Volume.Sep, Finset.forall_mem_image]; exact fun r _ j _ => φ.apart (φ.apart (apart r j).symm).symm)
  simp only [Finset.forall_mem_image, Finset.mem_univ, forall_const] at ev od
  refine tens (union (u := (φ <| u ·)) fun r => by simpa using (kind r).2 1) (k a l).2 g _ (finite_range _) (image_subset_iff.2 (range_subset_iff.2 fun j => ?_))
  rw [mem_preimage, Finset.sum_apply, Finset.mul_sum, map_sum, Finset.smul_sum]
  refine sum_mem fun r _ => ?_
  convert Submodule.smul_mem _ (op (g • γ r)) (subset_span (mul_mem_tens (mem_range_self (f := (φ <| u ·)) r) (mem_range_self (f := fun j => φ (emb K F (a j) * C.pad i t)) j)))
  change _ = _ * emb K X.F (g • γ r)
  rw [← ev, ← od]
  simp only [Pi.mul_apply, fn_apply, cs_apply, Cells.pad, mul_assoc, ← (comm' (on.apply r) (lies_emb (o.apply j))).left_comm]
  simp only [map_mul, smul_mul', const, map_smul, mul_assoc]

theorem Spanned.isTailTerm_of_spanned [Serves K F] (sp : Spanned X C φ deg) (h : Seed C) : C.IsTailTerm X φ deg := fun w w0 top U mem => by
  by_cases ne : C.V w = 0
  · obtain ⟨_, k⟩ := ((X.tendsto_pad _).eventually (X.eventually_span mem)).exists
    exact .of_forall fun _ _ _ _ => k 1 _ (finite_range _) (by simp [Cells.pad, ne, range_subset_iff])
  obtain ⟨ε, p, V, v, W, mW, cancel⟩ := exists_cancel X mem
  obtain ⟨t, le, ne, narrow, most⟩ := sp.most const ne top v mW
  have t0 := norm_pos_iff.2 ne
  obtain ⟨m, large⟩ := exists_nat_one_div_lt (half_pos p)
  obtain ⟨θ, θ0, small⟩ := exists_pos_mul_lt (half_pos p) (m + 1)
  obtain ⟨η, η0, tiny⟩ := exists_pos_mul_lt θ0 (2 * (‖C.V t‖⁻¹ + 1))
  filter_upwards [h.degree w0 top (h.nonneg ne) le η0] with i ⟨c, low⟩ n a few
  obtain ⟨x, T, cT, sT, ox, near, late⟩ := most _ (mul_pos η0 (h.pos i))
  have e := times_pairs (C := C) (v := w) (w := t) i lies_one
  simp only [smul_one, map_one, mul_one] at e
  obtain ⟨z, nz, low⟩ : Low C (2 * η * ‖C.p i‖) (fn C (C.g • C.pad i w) * pad C t - x * cs C (C.g • C.p i * c)) :=
    (low.add (near.right (C.g • C.p i * c))).of (by rw [e]; simp [Cells.pad, sub_mul, mul_assoc])
  generalize C.g • C.p i * c = c at low
  obtain ⟨k, low, narrow, late, rich, thin⟩ := (low.and <| narrow.and <| late.and <| (h.rich t (ε / 4 * ‖C.V t‖) (by positivity)).and (h.tiny (η := ε / 4) (by positivity))).exists
  have μ := h.pos k; have Λ0 := div_pos t0 μ
  obtain ⟨n', lo, hi⟩ : ∃ n : ℕ, 1 < (n + 1) * ‖C.p k‖ ∧ n * ‖C.p k‖ ≤ 1 :=
    ⟨_, (div_lt_iff₀ μ).1 (Nat.lt_floor_add_one _), (le_div_iff₀ μ).1 (Nat.floor_le (by positivity))⟩
  obtain ⟨A, sA, cA, ox⟩ := ox.exists_countable
  have off := union_subset (first_off (C := C)) sA
  obtain ⟨f, fix, oa⟩ := exists_move (C.countable.image C.g) (C.countable.union cA) (subset_compl_iff_disjoint_left.1 off) (lies_pi.2 (OpField.lies <| C.g • a ·))
  obtain ⟨R, sR, cR, on⟩ := (lies_prod.2 ⟨oa, ((C.lies_pad i w).image C.g).mono (subset_compl_comm.1 off)⟩).exists_countable
  obtain ⟨oa, os⟩ := lies_prod.1 on
  obtain ⟨sS, sA⟩ := union_subset_iff.1 (subset_compl_comm.1 sR)
  have moved (l) : (f * C.g) • φ (emb K F (a l) * C.pad i w) = φ (emb K F (f • C.g • a l) * C.g • C.pad i w) := by
    rw [← map_smul, smul_mul', ← map_smul, mul_smul, mul_smul, ((C.lies_pad i w).image C.g).fixed fix]
  generalize C.g • C.pad i w = s at *
  obtain ⟨B, oB⟩ := Cells.exists_copies (C.idem_p k) hi (cT.union cR) (lies_p (by simpa using ⟨sT, sS⟩))
  replace oB := (lies_prod.1 oB).1
  have ob (j) : Lies Rᶜ (emb K F (B.a j)) := lies_emb ((oB.apply j).mono (by simp))
  replace ox := (ox.apply k).mono sA
  replace oa (l) : Lies R (emb K F (f • C.g • a l)) := lies_emb (oa.apply l)
  obtain ⟨σ, mσ, big, g, y, ny, -, den⟩ := exists_denominator (K := K) (θ := θ) (finite_range fun l => φ (emb K F (f • C.g • a l) * s))
    (finite_range fun j => φ (emb K F (B.a j) * C.pad k t)) (finite_range fun j => φ (emb K F (B.a j) * x k)) (by
      rintro _ ⟨l, rfl⟩ _ (⟨j, rfl⟩ | ⟨j, rfl⟩) <;> refine ⟨R, φ.lies_iff.2 (lies_mul (oa l) os), φ.lies_iff.2 (lies_mul (ob j) ?_)⟩
      exacts [(C.lies_pad ..).mono sS, ox]) Λ0 (by
      rw [← image2_mul, image2_range, ← iUnion_singleton_eq_range]
      refine ((excess_iUnion ..).trans (Finset.sum_le_card_nsmul _ _ (2 * η * ‖C.p i‖ * ‖C.p k‖ * (‖C.V t‖⁻¹ + 1)) ?each)).trans_lt ?total
      case each =>
        rintro ⟨l, j⟩ -
        have ca := (comm' (oa l) (lies_mul (ob j) ox)).eq
        dsimp only; generalize f • C.g • a l = a at ca
        refine (excess_le (r := ‖z‖ / (‖C.V t‖ / ‖C.p k‖)) (y := φ (emb K F a * emb K F (B.a j) * ((s * C.pad k t - x k * emb K F c) * emb K F (1 - z)))) (by positivity)
          ((Rk_span_le_norm (a := z) ?_).trans (by rw [mul_div_cancel₀ _ Λ0.ne']))).trans ?_
        · refine Submodule.mem_sup.2 ⟨_, Submodule.smul_mem _ (op (a * c * (1 - z))) (subset_span (mem_range_self j)), _, mem_ideal.2 dvd_rfl, ?_⟩
          change _ * emb K X.F _ + _ = _ - _ * emb K X.F _
          simp only [MulOpposite.unop_op, ← const, ← map_mul φ, ← map_add φ, ← map_sub φ]; congr 1
          rw [(comm' os (ob j)).mul_mul_mul_comm, mul_assoc a, map_mul _ a, ← mul_assoc _ (emb K F a), ← ca]
          simp only [map_mul, map_sub, map_one]; noncomm_ring
        · change ‖(s * C.pad k t - x k * emb K F c) * _‖ ≤ _ at low
          grw [φ.rank_map, rank_mul_le_right, low, sub_le_self _ (norm_nonneg z), nz]; field_simp; rfl
      case total =>
        refine lt_of_le_of_lt ?_ tiny
        refine le_trans (le_of_eq ?_) (mul_le_of_le_one_left (by positivity) ((mul_le_of_le_one_left (by positivity) few).trans hi))
        simp; ring) m.succ_pos
  refine cancel _ (narrow B.a hi) _ (late B.a (oB.mono (by simp)) hi) σ mσ (g * (f * C.g)) (finite_range _) ?_
    (ny.trans (by simp only [one_div, Nat.cast_succ] at large ⊢; nlinarith [m.cast_nonneg (α := ℝ)])) (forall_mem_range.2 fun l => ?_)
  · have one := (le_excess_iff (x := φ (C.e k)) (V := C.V t) (c := ε / 4 * ‖C.V t‖) Λ0).2 fun z => by
      rw [← const, ← map_mul, φ.rank_map, div_mul_eq_mul_div ‖C.V t‖, le_div_iff₀ μ]; exact rich z
    have all := excess_copies (x := φ (C.pad k t)) B (by rw [← const, ← map_mul, Cells.pad, ← mul_assoc, h.target]) Λ0
    rw [← const, ← map_mul, show _ / _ = (1 - ε / 4) * ‖C.p k‖ by field_simp, ← Cells.pad] at one
    simp only [mul_singleton, ← range_comp', ← const, ← map_mul] at all
    grw [← one, big] at all; push_cast at all; nlinarith
  · obtain ⟨apart, k⟩ := den _ (mem_range_self l)
    rwa [mul_smul, moved, ← apart.commute.eq]

end FormsAsCovers.Near.Diagonal
