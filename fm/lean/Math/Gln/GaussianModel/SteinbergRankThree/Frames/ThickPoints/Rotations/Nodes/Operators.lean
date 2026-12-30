import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.Rotations.Nodes.Defs
import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.Rotations.Nodes.Degree

noncomputable section

namespace SteinbergRankThree.Rotations
open Maass Half Lam Filter Finset IsUltrametricDist
open scoped NNReal

variable [Datum] {σ : Scale} {P Q : Type} [Leaf P] [Leaf Q] {𝕜 : Coef} {F : P × Q → Cl} {f : (Fin 3 → Hs) → Cl} {n ρ : ℕ} {w : Hs}

theorem exists_sum_mul (h : IsFn 𝕜 F) : ∃ (ι : Type) (_ : Fintype ι) (u : ι → P → Cl) (v : ι → Q → Cl),
    (∀ a, IsFn 𝕜 (u a)) ∧ (∀ a, IsFn 𝕜 (v a)) ∧ F = fun z => ∑ a, u a z.1 * v a z.2 := by
  induction h using IsFn.induction with
  | const c m => exact ⟨Unit, inferInstance, _, _, fun _ => isFn_const m, fun _ => isFn_one, by simp⟩
  | coord j =>
    obtain j | j := j
    exacts [⟨Unit, inferInstance, _, _, fun _ => isFn_coord j, fun _ => isFn_one, by simp⟩,
      ⟨Unit, inferInstance, _, _, fun _ => isFn_one, fun _ => isFn_coord j, by simp⟩]
  | wall a m =>
    obtain ⟨a, m, rfl⟩ | ⟨a, m, rfl⟩ := m
    exacts [⟨Unit, inferInstance, _, _, fun _ => isFn_wall_inv m, fun _ => isFn_one, by simp⟩,
      ⟨Unit, inferInstance, _, _, fun _ => isFn_one, fun _ => isFn_wall_inv m, by simp⟩]
  | add _ _ _ _ h k =>
    obtain ⟨⟨ι, _, u, v, a, b, rfl⟩, κ, _, u', v', c, d, rfl⟩ := And.intro h k
    exact ⟨ι ⊕ κ, inferInstance, Sum.elim u u', Sum.elim v v', Sum.forall.2 ⟨a, c⟩, Sum.forall.2 ⟨b, d⟩, by simp⟩
  | mul _ _ _ _ h k =>
    obtain ⟨⟨ι, _, u, v, a, b, rfl⟩, κ, _, u', v', c, d, rfl⟩ := And.intro h k
    exact ⟨ι × κ, inferInstance, _, _, fun j => (a j.1).mul (c j.2), fun j => (b j.1).mul (d j.2), by
      simp only [sum_mul_sum, Fintype.sum_prod_type, mul_mul_mul_comm (u _ _) (v _ _)]⟩

theorem coeff_taylor_pair (h : IsFn 𝕜 F) (x y d e) :
    (taylor x fun u => (taylor y fun v => F (u, v)).coeff e).coeff d = (taylor (x, y) F).coeff (d.sumElim e) := by
  obtain ⟨ι, _, u, v, a, b, rfl⟩ := exists_sum_mul h
  have l (z) := (HasTaylor.sum (s := univ) fun j _ => ((b j).hasTaylor y).smul (u j z)).eq
  simp only [l, map_sum, MvPowerSeries.coeff_smul]
  rw [(HasTaylor.sum fun j _ => ((a j).hasTaylor x).mul (hasTaylor_const x _)).eq,
    IsFn.taylor_sum fun j _ => ((a j).comp isFn_fst).mul ((b j).comp isFn_snd)]
  simp only [map_sum, MvPowerSeries.coeff_mul_C, (a _).coeff_taylor_prod (b _)]

theorem degree_sumElim (d : Var P →₀ ℕ) (e : Var Q →₀ ℕ) : (d.sumElim e).degree = d.degree + e.degree := by
  simp [Finsupp.degree_eq_sum]

theorem exists_halves (β : Jet (P × Q) n) : ∃ d : Jet P n × Jet Q n, d.1.1.sumElim d.2.1 = β.1 := by
  obtain ⟨⟨d, d'⟩, e : Finsupp.sumElim d d' = _⟩ := Finsupp.sumFinsuppEquivProdFinsupp.symm.surjective β.1
  have l := β.2
  rw [← e, degree_sumElim] at l
  exact ⟨(⟨d, by omega⟩, ⟨d', by omega⟩), e⟩

def pairAt (f : (Fin 3 → Hs) → Cl) (w : Hs) (y : Hs × Hs) : Cl := f ![w, y.1, y.2]

theorem isFn_pairAt (h : IsFn 𝕜 f) {w : P → Hs} {y : P → Hs × Hs} (a : IsFn 𝕜 w) (b : IsFn 𝕜 y) : IsFn 𝕜 fun z => pairAt f (w z) (y z) :=
  h.comp (isFn_pi fun j => by fin_cases j; exacts [a, isFn_fst.comp b, isFn_snd.comp b])

theorem eventually_pairAt (h : IsFn 𝕜 f) (w) : ∀ᶠ 𝕜 in atTop, IsFn 𝕜 (pairAt f w) := by
  filter_upwards [eventually_ge_atTop 𝕜, Coef.eventually_has w] with _ l k using isFn_pairAt (h.mono l) (isFn_point k) isFn_id

theorem exists_pairAt_mem (h : f ∈ Sec 𝕜 (region _ ρ) 1) (m : w ∈ region Hs ρ) : ∃ 𝕜, pairAt f w ∈ Sec 𝕜 (region _ ρ) 1 :=
  (eventually_pairAt h.1 w).exists.imp fun _ k => ⟨k, fun y o => h.2 _ (by simp_all [Fin.forall_fin_succ])⟩

def nodeOper (p : Hs) (δ : Dˣ) (r : Jet (Hs × Hs) n → (Fin 3 → Hs) → Cl) (f : (Fin 3 → Hs) → Cl) (z : Fin 3 → Hs) : Cl :=
  ∑ β, r β z * jetOf n (unitMat δ • p, unitMat δ • z 0) (pairAt f (z 0)) β

variable {η : ℝ} {c : σ → ℕ} {r : ∀ i : σ, Jet (Hs × Hs) (expo η i) → (Fin 3 → Hs) → Cl}

theorem isOper_nodeOper (hc : IsCount c) (h : ∀ᶠ i in σ.𝒰, ∀ β, Grows 𝕜 (c i) (r i β)) (p δ) : IsOper fun i => nodeOper p δ (r i) := by
  obtain ⟨K, k, l⟩ := ((Coef.eventually_has p).and (eventually_ge_atTop 𝕜)).exists
  have x : IsFn K fun z : Fin 3 → Hs => (unitMat δ • p, unitMat δ • z 0) := (Hs.isFn_smul (isFn_point k) _).prodMk (Hs.isFn_smul (isFn_apply 0) _)
  refine ⟨⟨K, h.mono fun i h L o => ⟨fun {f} a => ?_, fun a b => funext fun z => ?_, fun {c f} _ a => funext fun z => ?_⟩⟩, fun R => ?_⟩
  · exact .sum fun β _ => ((h β).isFn.mono (l.trans o)).mul
      (isFn_coeff_taylor (F := fun z : Fin 3 → Hs => pairAt f (z 0)) (isFn_pairAt a (by is_fn) isFn_snd) (x.mono o) _)
  · obtain ⟨_, a, b⟩ := ((eventually_pairAt a (z 0)).and (eventually_pairAt b (z 0))).exists
    exact (sum_congr rfl fun β _ => (congrArg _ (congrFun (jetOf_add a b) β)).trans (mul_add ..)).trans sum_add_distrib
  · obtain ⟨_, a⟩ := (eventually_pairAt a (z 0)).exists
    exact (sum_congr rfl fun β _ => (congrArg _ (congrFun (jetOf_const_mul c a) β)).trans (mul_left_comm ..)).trans (mul_sum ..).symm
  obtain ⟨S, maps⟩ := x.exists_mapsTo R
  refine ⟨R ⊔ S, (((hc.mul_const (R + 1)).add ((IsCount.expo η).const_mul (R ⊔ S + 1))).pow_le_size ℓ).imp fun t e => ?_⟩
  filter_upwards [e, h] with i e h L f a z m
  obtain ⟨_, a⟩ := exists_pairAt_mem a (region_mono le_sup_left (mem_region_pi.1 m 0))
  refine nnnorm_sum_le_of_forall_le fun β _ => le_trans ?_ e
  rw [nnnorm_mul, pow_add]
  exact mul_le_mul' ((h β).le m) (NNReal.coe_le_coe.1 (by simpa using norm_jetOf_le (B := 1) a.1 a.2 (region_mono le_sup_right (maps m)) β))

theorem exists_isNode (hc : IsCount c) (h : ∀ᶠ i in σ.𝒰, ∀ β, Grows 𝕜 (c i) (r i β)) (p δ) :
    ∃ Ψ, IsNode p δ η Ψ ∧ ∀ i 𝕜 f, IsFn 𝕜 f → Ψ i f = nodeOper p δ (r i) f := by
  choose d e using fun i : σ => exists_halves (P := Hs) (Q := Hs) (n := expo η i)
  let Ψ (i) (f : (Fin 3 → Hs) → Cl) (z) := ∑ β, r i β z *
    jetOf (expo η i) (unitMat δ • p) (fun y => jetOf (expo η i) (unitMat δ • z 0) (fun y' => f ![z 0, y, y']) (d i β).2) (d i β).1
  have eq (i 𝕜 f) (a : IsFn 𝕜 f) : Ψ i f = nodeOper p δ (r i) f := funext fun z => sum_congr rfl fun β _ => by
    obtain ⟨_, a⟩ := (eventually_pairAt a (z 0)).exists
    exact congrArg _ ((coeff_taylor_pair a ..).trans (by rw [e]; rfl))
  refine ⟨Ψ, ⟨(isOper_nodeOper hc h p δ).congr (.of_forall fun i 𝕜 f a => (eq i 𝕜 f a).symm),
    fun i u v z => ∑ β with d i β = (u, v), r i β z, fun i f z => ?_⟩, eq⟩
  simp only [Ψ, sum_mul]
  rw [← sum_fiberwise _ (d i), Fintype.sum_prod_type]
  exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => sum_congr rfl fun β m => by rw [(mem_filter.1 m).2]

end SteinbergRankThree.Rotations
