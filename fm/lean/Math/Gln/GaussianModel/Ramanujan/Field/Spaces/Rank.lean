import Gln.GaussianModel.Foundations.Laurent.OperatorsAndLabels.RankComparison
import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.OperatorField
import Gln.GaussianModel.Foundations.Ultralimits.Completeness

noncomputable section
namespace RamanujanBound
open GaussianFoundations GaussianFoundations.Laurent Lin.Sub Filter Topology

variable {R : Type} [OpField R] {M N : Lin}

@[simp] theorem smul_algebraMap {K : Type*} [CommSemiring K] [Algebra K R] (g : Laurent.Sym) (a : K) : g • algebraMap K R a = algebraMap K R a := by
  obtain ⟨θ, u, -, h⟩ := OpField.swaps g ∅ (fun _ => algebraMap K R a) (by simp) (by simp)
  exact u.mul_right_cancel ((h 0).symm.trans (Algebra.commutes ..).symm)

theorem lies_algebraMap {K : Type*} [CommSemiring K] [Algebra K R] {S : Set Site} (a : K) : Lies S (algebraMap K R a) := .of_fixed (by simp)

theorem rank_unique {r : R → ℝ} (left : ∀ x y, r (x * y) ≤ r x) (right : ∀ x y, r (x * y) ≤ r y)
    (add : ∀ {e f}, e * e = e → f * f = f → e * f = 0 → f * e = 0 → r (e + f) = r e + r f) (x : R) : r x = r 1 * ‖x‖ := by
  have zero : r 0 = 0 := by simpa using @add 0 0
  have mono {x y : R} (l : ‖x‖ ≤ ‖y‖) : r x ≤ r y := by obtain ⟨a, b, rfl⟩ := exists_factor l; exact (left ..).trans (right ..)
  have pos : 0 ≤ r 1 := zero ▸ mono (by simp)
  have mul (k : ℕ) (z : R) (l : k * ‖z‖ ≤ 1) : ∃ y : R, ‖y‖ = k * ‖z‖ ∧ r y = k * r z := by
    obtain ⟨e, o, a, b⟩ := exists_orthogonal R k (norm_nonneg z) l
    have (s : Finset (Fin k)) : r (∑ i ∈ s, e i) = s.card * r z := by
      induction s using Finset.cons_induction with
      | empty => simpa
      | cons i s n h =>
        rw [Finset.sum_cons, add (o.idem i) o.isIdempotentElem_sum (o.mul_sum_of_notMem n), h, (mono (a i).le).antisymm (mono (a i).ge), Finset.card_cons]
        · push_cast; ring
        rw [Finset.sum_mul]; exact Finset.sum_eq_zero fun j m => o.ortho (ne_of_mem_of_not_mem m n)
    exact ⟨_, b, by simp [this]⟩
  have near (n : ℕ) (p : 1 ≤ (n : ℝ)) : n * |r x - r 1 * ‖x‖| ≤ r 1 := by
    have q : 0 < (n : ℝ) := by linarith
    obtain ⟨z, -, e⟩ := exists_idempotent R (inv_nonneg.2 q.le) (inv_le_one_of_one_le₀ p)
    have (k : ℕ) (l : k ≤ n) := mul k z (by rw [e, mul_inv_le_iff₀ q]; simpa)
    have l : n * ‖x‖ ≤ n := mul_le_of_le_one_right q.le (rank_le_one x)
    obtain ⟨u, a, a'⟩ := this n le_rfl
    obtain ⟨v, b, b'⟩ := this ⌊n * ‖x‖⌋₊ (Nat.floor_le_of_le l)
    obtain ⟨w, c, c'⟩ := this ⌈n * ‖x‖⌉₊ (Nat.ceil_le.2 l)
    replace a : ‖u‖ = ‖(1 : R)‖ := by simp [a, e, q.ne']
    rw [(mono a.le).antisymm (mono a.ge)] at a'
    replace b : r v ≤ r x := mono (by rw [b, e, mul_inv_le_iff₀' q]; exact Nat.floor_le (by positivity))
    replace c : r x ≤ r w := mono (by rw [c, e, le_mul_inv_iff₀' q]; exact Nat.le_ceil _)
    have z0 : 0 ≤ r z := zero ▸ mono (by simp)
    rw [a']
    refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨?_, ?_⟩) q.le
    · nlinarith [Nat.lt_floor_add_one (n * ‖x‖)]
    · nlinarith [Nat.ceil_lt_add_one (show 0 ≤ n * ‖x‖ by positivity)]
  by_contra h
  have t := tendsto_natCast_atTop_atTop (R := ℝ)
  obtain ⟨n, a, b⟩ := ((t.eventually_ge_atTop 1).and ((t.atTop_mul_const (abs_sub_pos.2 h)).eventually_gt_atTop (r 1))).exists
  exact (near n a).not_gt b

@[simp] theorem norm_ringHom {R' : Type} [OpField R'] (φ : R →+* R') (x : R) : ‖φ x‖ = ‖x‖ := by
  simpa using rank_unique (r := fun x => ‖φ x‖) (by simp [OpField.rank_mul_le_left]) (by simp [OpField.rank_mul_le_right])
    (fun a b c d => by rw [map_add, OpField.rank_add] <;> simp [← map_mul, *]) x

variable [Ranked N]

theorem norm_action (φ : R →+* Op N) (x : R) : ‖φ x‖ = ‖x‖ := by
  refine (rank_unique (r := fun x => ‖φ x‖) (fun x y => ?_) (fun x y => ?_) (fun {e f} a b c d => ?_) x).trans (by simp [← Op.rk_range])
  · rw [map_mul]; exact rk_mono Op.range_mul_le
  · simpa only [Op.rk_ker, sub_le_sub_iff_left, map_mul] using rk_mono (show (φ y).ker ≤ (φ x * φ y).ker from fun _ => by simp +contextual)
  apply_fun φ at a b c d
  simp only [map_mul, map_zero] at a b c d
  have : (φ e).range ⊓ (φ f).range = ⊥ := bot_unique fun v ⟨m, n⟩ => unit_fun_eq.2 <| by
    rw [← (Op.mem_range_idem a).1 m, ← (Op.mem_range_idem b).1 n, ← Op.mul_apply, c]; rfl
  simpa [this, ← Op.range_add a b c d] using rk_sup_add_inf (φ e).range (φ f).range

theorem op_map_injective [Ranked M] (i : Emb M N) : Function.Injective (Op.mapHom i.toHom) := fun _ _ e => by simpa using congr(Op.graph $e)

theorem exists_action_lift [Ranked M] {A : Type*} [Ring A] (i : Emb M N) (φ : A →+* Op N) (h : ∀ a, ∃ X, i X = (φ a).graph) :
    ∃ ψ : A →+* Op M, ∀ a, Op.mapHom i.toHom (ψ a) = φ a := by
  have (a : A) : ∃ x, Op.mapHom i.toHom x = φ a := by
    obtain ⟨X, e⟩ := h a
    obtain ⟨x, rfl⟩ := (Op.exists_graph (Γ := X)).2 ⟨i.eq_iff.1 (by simp [e]), i.eq_iff.1 (by simp [e])⟩
    exact ⟨x, Op.graph_inj.1 (by simpa using e)⟩
  choose ψ e using this
  have j := op_map_injective i
  exact ⟨.mk' ⟨⟨ψ, j (by simp only [e, RingHom.map_one])⟩, fun _ _ => j (by simp only [e, map_mul])⟩ fun _ _ => j (by
    simp only [MonoidHom.coe_mk, OneHom.coe_mk, e, map_add]), e⟩

theorem exists_action_lim {I : Type} {A : Type*} [Ring A] {𝒰 : Ultrafilter I} {L : I → Lin} [∀ i, Ranked (L i)] {P : Families L} (Λ : UltraOn 𝒰 P N)
    (φ : ∀ i, A →+* Op (L i)) (h : ∀ a, P fun i => (φ i a).graph) : ∃ ψ : A →+* Op N, ∀ a, (ψ a).graph = Λ.lim fun i => (φ i a).graph := by
  have t {ι : Type} [Finite ι] (X : P.toClass.lin.Sub ι) : P fun i => term i (P.toClass.incl X) := P.toClass.incl_mem X
  let π (i) := (term (L := L) i).comp P.toClass.incl
  have inj {ι : Type} [Finite ι] {X Y : P.toClass.lin.Sub ι} (e : ∀ i, π i X = π i Y) : X = Y := by
    rw [← P.toClass.incl_eq_iff, ← family_term (P.toClass.incl X), ← family_term (P.toClass.incl Y)]; exact congrArg _ (funext e)
  have (a : A) : ∃ x, ∀ i, Op.mapHom (π i) x = φ i a := by
    obtain ⟨X, e⟩ : ∃ X, ∀ i, π i X = (φ i a).graph := ⟨P.toClass.toLin (family fun i => (φ i a).graph) (by simpa using h a), by simp [π]⟩
    obtain ⟨x, rfl⟩ := (Op.exists_graph (Γ := X)).2 ⟨inj (by simp [e]), inj (by simp [e])⟩
    exact ⟨x, fun i => Op.graph_inj.1 (by simpa using e i)⟩
  choose ψ e using this
  have j {x y} (h : ∀ i, Op.mapHom (π i) x = Op.mapHom (π i) y) : x = y := Op.graph_inj.1 (inj fun i => by simpa using congr(Op.graph $(h i)))
  refine ⟨(Op.mapHom (Λ.limHom π t)).comp (.mk' ⟨⟨ψ, j (by simp only [e, RingHom.map_one, implies_true])⟩, fun _ _ => j (by simp only [e, map_mul, implies_true])⟩
    fun _ _ => j (by simp only [MonoidHom.coe_mk, OneHom.coe_mk, e, map_add, implies_true])), fun a => ?_⟩
  simp only [← e, Op.mapHom_apply, Op.graph_map, RingHom.comp_apply]; rfl

end RamanujanBound
