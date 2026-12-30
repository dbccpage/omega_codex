import Gln.GaussianModel.RationalPoints.Construction.Transport.Chain.Defs
import Gln.GaussianModel.RationalPoints.Scalars.Basic

noncomputable section
namespace GaussianFoundations.Points.Construction.Transport
open Filter Function Matrix Lin.Sub LineBundle Fam
variable {k : Type} [Field k] {L : Lin} [Module k L.M] [Linear k L] {ι β J F G Ω V : Type} [Finite ι] [Finite β] [Finite J] [Finite F] [Finite G]
  [AddCommGroup V] [Module k V]

def points (z : F → Ω) : Finset Ω := (Set.finite_range z).toFinset

@[simp] theorem mem_points {z : F → Ω} {u} : u ∈ points z ↔ ∃ a, z a = u := by simp [points]

theorem card_points {z : F → Ω} (i : Injective z) : (points z).card = Nat.card F := by
  rw [points, ← Nat.card_eq_card_finite_toFinset, Nat.card_range_of_injective i]

section
variable (w : β → Ω → k) (g : Ω → k) (z : F → Ω) {N : L.Sub (β × ι)}

variable (ι) in
def valMat : Matrix (F × ι) (β × ι) k := .of fun p => (g (z p.1) • evalAt ι w (z p.1)) p.2

omit [Finite F] in
@[simp] theorem act_valMat (x : β × ι → V) (p) : act (valMat ι w g z) x p = g (z p.1) • act (evalAt ι w (z p.1)) x p.2 :=
  congrFun (smul_act (evalAt ι w (z p.1)) x (g (z p.1))) p.2

theorem part_valMat (f : G → F) : part f (N.scalarMap₂ (valMat ι w g z)) = N.scalarMap₂ (valMat ι w g fun b => z (f b)) := by
  ext; simp [mem_part, funext_iff (f := act (valMat ι w g fun b => z (f b)) _), ← funext_iff]

variable {w g z} {Y : Ω → L.Sub ι}

theorem valMat_le (h : ∀ a, N ≤ (Y (z a)).scalarComap (evalAt ι w (z a))) : N.scalarMap₂ (valMat ι w g z) ≤ pi fun a => Y (z a) :=
  scalarMap_le_iff_le_scalarComap.2 fun _ m => mem_pi.2 fun a => by simp only [LinearMap.toAddMonoidHom_coe, actₗ_apply, act_valMat]; exact (Y _).smul_mem _ (h a m)

theorem kcomap_valMat (n : ∀ a, g (z a) ≠ 0) : (pi fun a => Y (z a)).scalarComap (valMat ι w g z) = Curve.cut w (points z) Y := by
  ext x
  simp only [mem_scalarComap, Lin.Sub.mem_pi, act_valMat, Curve.mem_cut, mem_points, forall_exists_index, forall_apply_eq_imp_iff]
  exact forall_congr' fun a => ((Y _).toSubmodule k).smul_mem_iff (n a)

end

variable [Ground k]

theorem eval_mem_vec [Variety k Ω] {w : β → Ω → k} {σ : LineBundle Ω} (h : ∀ b, w b ∈ σ.sec) (x : β × ι → V) :
    (fun u => act (evalAt ι w u) x) ∈ σ.vec (ι → V) := by
  have := Fintype.ofFinite β
  convert sum_mem (t := .univ) fun b _ => smul_mem_vec (h b) fun i => x (b, i)
  ext; simp [act_evalAt]

theorem exists_eval [Variety k Ω] {w : β → Ω → k} {σ : LineBundle Ω} (h : σ.sec ≤ .span k (.range w)) {f} (m : f ∈ σ.vec (ι → V)) :
    ∃ x, ∀ u, act (evalAt ι w u) x = f u := by
  have := Fintype.ofFinite β
  induction m using Submodule.span_induction with
  | mem _ m =>
    obtain ⟨f, m, v, rfl⟩ := m
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 (h m)
    exact ⟨fun p => c p.1 • v p.2, fun u => by ext; simp [act_evalAt, Finset.sum_smul, smul_smul, mul_comm]⟩
  | zero => exact ⟨0, by simp⟩
  | add _ _ _ _ a b => exact let ⟨x, a⟩ := a; let ⟨y, b⟩ := b; ⟨x + y, by simp [a, b]⟩
  | smul c _ _ a => exact let ⟨x, a⟩ := a; ⟨c • x, by simp [a]⟩

variable (k) in
abbrev std (a : ℤ) : LineBundle (M k) := ofDiv (.single 0 a)

theorem mem_std (a : ℤ) (b) : secBasis (.single (0 : M k) a) b ∈ (std k a).sec := by simpa using secBasis_mem _ b

theorem exists_multiplier (ξ : LineBundle (M k)) {a : ℤ} {Q : Finset (M k)} (l : a + 2 ≤ ξ.deg + Q.card) (z : F → M k) :
    ∃ g ∈ (ξ * ofDiv (divOf Q) / std k a).sec, ∀ b, g (z b) ≠ 0 := (generated_of_deg (by simp; omega)).exists_ne_zero z

theorem eventually_finset {α : Type*} {l : Filter α} [CountableInterFilter l] {s : Set Ω} (c : s.Countable) {P : Finset Ω → α → Prop} (h : ∀ S, ∀ᶠ p in l, P S p) :
    ∀ᶠ p in l, ∀ S : Finset Ω, ↑S ⊆ s → P S p :=
  ((eventually_countable_ball ((Set.countable_ofPred_finite_subset c).preimage Finset.coe_injective)).2 fun S _ => h S).mono fun _ h S l => h S ⟨S.finite_toSet, l⟩

omit [Ground k] in
theorem points_subset (z : F → tors k) : ↑(points fun a => (z a).1) ⊆ (tors k : Set (M k)) := by simp [Set.subset_def]

variable [Uncountable k] [Ranked L] (A : Matrix J (Fin 2) ℤ) (t : Fin 2 → ℤ) {w : β → M k → k} {Y Y' : (Fam (J → M k) L).Sub ι}
  {N : (Fam (J → M k) L).Sub (β × ι)} {Q : Finset (M k)}

theorem disjoint_points (h : ↑Q ⊆ poles k) (z : F → tors k) : Disjoint Q (points fun a => (z a).1) :=
  Finset.disjoint_left.2 fun _ a b => notMem_poles (points_subset z b) (h a)

theorem fibre_le_scalarComap {N : (Fam (J → M k) L).Sub F} {f : Matrix ι F k} (h : N ≤ Y.scalarComap f) : ∀ᶠ p in general _, N.fibre p ≤ (Y.fibre p).scalarComap f := by
  filter_upwards [Fam.le_iff.1 h, fibre_kcomap Y f] with p l e using e ▸ l

theorem eval_mem_fibre {s : Set (M k)} (c : s.Countable) (h : ∀ u ∈ s, N ≤ (shift (A *ᵥ t) u Y).scalarComap (evalAt ι w u)) : ∀ᶠ p in general _, ∀ ω : Torus k,
    (∀ j, ω j ∈ tors k) → ∀ u ∈ s, N.fibre (place A p ω) ≤ (Y.fibre (place A p (along ω t u))).scalarComap (evalAt ι w u) := by
  filter_upwards [general_place A ((eventually_countable_ball c).2 fun u m => (fibre_le_scalarComap (h u m)).and
    (fibre_pull Y (move_surjective (A *ᵥ t) u) (by fun_prop)))] with p h ω m u n
  rw [place_along, ← (h ω m u n).2]; exact (h ω m u n).1

variable (w N Y) in
theorem exc_fibre_values_eq_exc_cut : ∀ᶠ p in general _, ∀ ω : Torus k, (∀ j, ω j ∈ tors k) → ∀ {F : Type} [Finite F] (z : F → tors k) {g : M k → k}, (∀ a, g (z a) ≠ 0) →
    exc ((N.fibre (place A p ω)).scalarMap₂ (valMat ι w g (fun a => (z a).1))) (pi fun a => Y.fibre (place A p (along ω t (z a)))) =
      exc N (Curve.cut w (points (fun a => (z a).1)) fun u => shift (A *ᵥ t) u Y) := by
  filter_upwards [general_place A (eventually_finset countable_tors fun S => (fibre_cut_shift (A *ᵥ t) w Y S).and
    (eventually_excess_fibre_eq N (Curve.cut w S fun u => shift (A *ᵥ t) u Y)))] with p h ω m F _ z g n
  obtain ⟨a, b⟩ := h ω m _ (points_subset z)
  simp only [place_along]
  rw [excess_scalarMap_eq_excess_scalarComap, ← b, a, ← kcomap_valMat n]

variable [Complete L]

theorem valued_values {σ : LineBundle (M k)} (s : ∀ b, w b ∈ σ.sec) (pole : ↑Q ⊆ poles k) (le : Y ≤ Y') (hi : N ≤ Γ (A *ᵥ t) w Y')
    (lo : N ≤ Curve.cut w Q fun u => shift (A *ᵥ t) u Y) {P : Class L} [P.HasScalars k] (n : P.fam _ N) (y : P.fam _ Y) :
    ∀ᶠ p in general _, ∀ ω : Torus k, (∀ j, ω j ∈ tors k) → ∀ {F : Type} [Finite F] (z : F → tors k) {twist ξ g},
      g ∈ (ξ * onLine ω t twist * ofDiv (divOf Q) / σ).sec → let W := Fibres.of A p Y Y' twist
      let X := (N.fibre (place A p ω)).scalarMap₂ (valMat ι w g (fun a => (z a).1)) ⊔ W.bot fun a => along ω t (z a)
      W.Has P (fun a => along ω t (z a)) X ∧ W.Valued ω t ξ (z · = ·) X := by
  replace hi := (le_Γ_iff _ _ ⟨_, _, σ.isSystem, s⟩).1 hi
  filter_upwards [general_place A n, general_place A y, general_place A (Fam.le_iff.1 le), eval_mem_fibre A t countable_poles fun u _ => hi u,
    eval_mem_fibre A t Q.countable_toSet (Curve.le_cut.1 lo), eval_mem_fibre A t countable_tors fun u _ => hi u] with p n y le hi lo top ω m F _ z twist ξ g h
  have tor (a j) : along ω t (z a) j ∈ tors k := add_mem (m j) (zsmul_mem (z a).2 _)
  refine ⟨⟨P.sup (P.kmap (n ω m)) (P.pi fun a => y _ (tor a)), le_sup_right, sup_le ?_ fun x h => mem_pi.2 fun a => le _ (tor a) (mem_pi.1 h a)⟩,
    .sup ⟨Q, pole, fun _ image => ?_⟩ (Fibres.valued_lo fun _ _ e => e ▸ rfl)⟩
  · exact valMat_le (Y := fun u => Y'.fibre (place A p (along ω t u))) fun a => top ω m _ (z a).2
  · obtain ⟨x, mem, rfl⟩ := mem_scalarMap.1 image
    refine ⟨fun u => g u • act (evalAt ι w u) x, ⟨_, mul_div_cancel σ _ ▸ mul_mem_vec (eval_mem_vec s x) h, fun q o => Lin.Sub.smul_mem _ _ (hi ω m q o mem),
      fun q o => Lin.Sub.smul_mem _ _ (lo ω m q o mem), by simp⟩, ?_⟩
    rintro a _ rfl; simp [Pi.smul_def]

theorem Γ_le_cut (s : InSystem w) (v : J → ℤ) (S) : Γ v w Y ≤ Curve.cut w S fun u => shift v u Y := (Fam.tame _ Y).sections_le_cut s (by simp)

theorem Γ_le_inf (s : InSystem w) (le : Y ≤ Y') (v : J → ℤ) (S) : Γ v w Y ≤ Γ v w Y' ⊓ Curve.cut w S fun u => shift v u Y :=
  le_inf (Curve.sections_mono (.of_forall fun u => (shift v u).mono le)) (Γ_le_cut s ..)

variable [CharZero k]

omit [Uncountable k] in
theorem exists_poles (n : ℕ) : ∃ Q : Finset (M k), ↑Q ⊆ poles k ∧ Q.card = n := infinite_poles.exists_subset_card_eq n

theorem atMost_of_le {h : ℤ → ℝ} (le : Y ≤ Y') (bound : ∀ (a : ℤ) (Q : Finset (M k)), let w := secBasis (.single (0 : M k) a)
      rk (Γ (A *ᵥ t) w Y' ⊓ Curve.cut w Q fun u => shift (A *ᵥ t) u Y) ≤ rk (Γ (A *ᵥ t) w Y) + h (a - Q.card)) :
    ∀ᶠ p in general _, ∀ twist (d : ℤ), (∀ ω, (onLine ω t twist).deg = d) → (Fibres.of A p Y Y' twist).AtMost t fun a => h (a + d + 2) := by
  let w (a : ℤ) := secBasis (.single (0 : M k) a)
  let C a Q (Y : (Fam (J → M k) L).Sub ι) := Curve.cut (w a) Q fun u => shift (A *ᵥ t) u Y
  filter_upwards [eventually_countable_forall.2 fun a => eventually_finset countable_poles fun Q => eventually_finset countable_poles fun S =>
    (exc_fibre_values_eq_exc_cut A t (w a) Y (C a S Y' ⊓ C a Q Y)).and (general_place A ((fibre_inf (C a S Y') (C a Q Y)).and
      ((fibre_cut_shift (A *ᵥ t) (w a) Y' S).and (fibre_cut_shift (A *ᵥ t) (w a) Y Q))))]
  rintro p gen twist d deg ω ξ F _ z N m - ⟨Q, pole, v⟩
  let a := ξ.deg + d + 2 + Q.card
  obtain ⟨g, sec, n⟩ := (generated_of_deg (ξ := std k a / (ξ * onLine ω t twist * ofDiv (divOf Q))) (by simp [a, deg])).exists_ne_zero fun b => (z b).1
  let S i := (Finset.range i).map ((infinite_poles (k := k)).natEmbedding.trans (.subtype _))
  have lim := (Fam.tendsto_cut (A *ᵥ t) Y' (inSystem_sec (.single 0 a)) (S := S) (fun _ _ l => by simpa [S]) (by simpa [S] using! tendsto_id)).inf_nhds
    (tendsto_const_nhds (x := C a Q Y))
  refine le_of_add_le_add_left ((ge_of_tendsto' ((continuous_rk.tendsto _).comp lim) fun i => ?_).trans ((bound a Q).trans_eq (by rw [add_sub_cancel_right])))
  replace gen := gen a Q pole (S i) fun _ h => let ⟨_, _, e⟩ := Finset.mem_map.1 h; e ▸ Subtype.prop _
  obtain ⟨e₁, e₂, e₃⟩ := gen.2 ω m
  have sub : N ≤ ((C a (S i) Y' ⊓ C a Q Y).fibre (place A p ω)).scalarMap₂ (valMat ι (w a) g⁻¹ (fun a => (z a).1)) ⊔ pi fun b => Y.fibre (place A p (along ω t (z b))) := fun y mem => by
    obtain ⟨v, ⟨f, vec, hi, lo, eq⟩, val⟩ := v y mem
    obtain ⟨x, ev⟩ := exists_eval (w := w a) (by simp [w]) (mul_mem_vec vec sec)
    refine mem_sup.2 ⟨_, mem_scalarMap.2 ⟨x, ?_, rfl⟩, _, mem_pi.2 fun b => ?_, add_sub_cancel ..⟩
    · rw [e₁, e₂, e₃]
      simp only [Lin.Sub.mem_inf, Curve.mem_cut, ev, ← place_along]
      exact ⟨fun u h => Lin.Sub.smul_mem _ _ (hi u (let ⟨_, _, e⟩ := Finset.mem_map.1 h; e ▸ Subtype.prop _)), fun u h => Lin.Sub.smul_mem _ _ (lo u h)⟩
    · exact (congrArg (· ∈ Y.fibre _) (by ext; simp [ev, n])).mp (add_mem (val b _ rfl) (eq _ (z b).2))
  have l := (excess_mono₃ sub le_rfl).trans (excess_sup_le₂ _ _ (pi fun b => Y.fibre (place A p (along ω t (z b)))))
  rw [excess_self₃, gen.1 ω m z fun b => inv_ne_zero (n b), excess_eq_rank_sub_rank_inf₂ (_ ⊓ _)] at l
  have s := inSystem_sec (.single (0 : M k) a)
  have := rk_mono (le_inf ((Γ_le_inf s le (A *ᵥ t) Q).trans (inf_le_inf_right _ (Γ_le_cut s _ (S i)))) (Γ_le_cut s _ (points (fun a => (z a).1))))
  exact (add_le_add this l).trans_eq (by simp [C, w])

end GaussianFoundations.Points.Construction.Transport
