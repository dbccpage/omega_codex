import Gln.GaussianModel.MaassForms.TwoLegs.ExactSolutions.StepsAndCount
import Gln.GaussianModel.MaassForms.TwoLegs.ExactSolutions.BlockComparison
import Gln.GaussianModel.MaassForms.TwoLegs.ExactSolutions.Blocks.MarkedLine.Value

noncomputable section
namespace Maass.Legs.Exact
open GaussianFoundations Finset Filter Topology Polynomial
open Blocks (size size_eq size_pos)
open Blocks.Jet (Ops Pol blk poly below valued obeys)
open scoped Kronecker
variable {τ : Scale} {F : Type} [Field F] [NumberField F] {L : Lin} [World L] {β : ℝ} {k : τ → ℕ} (len : IsLen (fun i => size (k i)) β)

include len in
theorem admissible_large (a : Blocks.Large F) : Adic.Admissible fun i => a.1 (k i) := by
  obtain ⟨⟨D, h⟩, c, l⟩ := And.intro a.2 (exists_le_mul len.2)
  refine ⟨(c : ℝ) • (D ⊔ 0), l.mono fun i l v _ _ => (h ..).trans (Real.exp_le_exp.2 ?_)⟩
  calc _ ≤ max (D v) 0 * (c * τ.N i) := by gcongr; exacts [le_max_left .., mod_cast l]
    _ = _ := by simp; ring

variable (𝓦 : Wide τ F L) (pos : 0 < β) (B : Chart fun i => Fin (size (k i))) (one : op 𝓦.toMatrices B (fun _ => 1) = 1)

def blocks : Blocks F L where
  div v := β • 𝓦.div v
  div_nonneg v x := mul_nonneg pos.le (𝓦.div_nonneg v x)
  scale := β * 𝓦.unit
  scale_pos := mul_pos pos 𝓦.unit_pos
  divisorDegree_div := by simp [𝓦.divisorDegree_div]
  div_inf h := Blocks.smul_inf_smul pos.le (𝓦.div_inf h)
  sites := B.sites
  act := .mk'
    { toFun a := AddMonoidHom.mk' (fun x => op 𝓦.toMatrices B (fun i => a.1 (k i)) (fun _ => x) ()) fun x y => congrFun (map_add (𝓦.act _) (fun _ => x) fun _ => y) ()
      map_one' := AddMonoidHom.ext fun x => congr($one (fun _ => x) ())
      map_mul' a b := AddMonoidHom.ext fun x => congr($(𝓦.act_mul B (admissible_large len a) (admissible_large len b)) (fun _ => x) ()) }
    fun a b => AddMonoidHom.ext fun x => congr($(𝓦.act_add B (admissible_large len a) (admissible_large len b)) (fun _ => x) ())
  graph a := (op 𝓦.toMatrices B fun i => a.1 (k i)).graph
  mem_graph _ _ := Lin.Map.mem_graph.trans (funext_iff.trans Unique.forall_iff)
  on_graph a := 𝓦.on_act B (admissible_large len a)
  bdl_graph a := 𝓦.bdl_graph B (admissible_large len a)
  deg_graph {a D} h := by
    rw [show Finsupp.linearCombination ℝ (fun v => β • 𝓦.div v) = β • Finsupp.linearCombination ℝ 𝓦.div by ext : 2; simp, LinearMap.smul_apply, ← map_smul]
    refine 𝓦.deg_graph B (admissible_large len a) fun v c l => ((len.2.mul_const (D v)).eventually_le_const l).mono fun i l _ _ => (h ..).trans ?_
    rwa [div_mul_eq_mul_div, div_le_iff₀ (mod_cast τ.N_pos i), mul_comm, ← Real.exp_le_exp] at l

local notation "𝓑" => blocks len 𝓦 pos B one

theorem exists_units (E : ℕ) {R : Set Site} (c : R.Countable) : ∃ (T : Polys 𝓦.toMatrices) (Z : Set Site) (e : Fin (E + 1) → Fin (E + 1) → L.Map Unit Unit),
    T.width = (E + 1 : ℕ) * β ∧ T.whole = ⊤ ∧ T.sites = Z ∪ B.sites ∧ Disjoint (R ∪ B.sites) Z ∧ (∀ j l, (On Z).HasMap (e j l)) ∧
    (∀ j l j' l' x, e j l (e j' l' x) = if l = j' then e j l' x else 0) ∧ ∑ j, e j j = 1 ∧
    ∀ (A : Ops F), (IsOp fun i => A.val (k i)) → ∀ l x, T.op (fun i => A.val (k i)) (e l 0 fun _ => x) = ∑ j, e j 0 fun _ => Blocks.act 𝓑 (blk A j l) x := by
  obtain ⟨Z, d, full⟩ := exists_chart 𝓦.toMatrices (ι := fun _ => Fin (E + 1)) (.const _) (.of_forall fun _ => ⟨0⟩) (c.union B.sites.countable_toSet)
  have d' := disjoint_coe.1 (Set.disjoint_union_left.1 d).2.symm
  have s (j l : Fin (E + 1)) : Adic.Admissible fun _ : τ => Matrix.single j l (1 : F) := .of_zero_one fun _ _ _ => (ite_eq_or_eq ..).symm
  have sum {ι : τ → Type} (R : Chart ι) {a : Fin (E + 1) → _} (h : ∀ j, Adic.Admissible (a j)) (S : Finset _) :
      ∑ j ∈ S, op 𝓦.toMatrices R (a j) = op 𝓦.toMatrices R fun i => ∑ j ∈ S, a j i := by
    induction S using Finset.cons_induction with
    | empty => simp
    | cons j S _ e => simp only [sum_cons, e, op_add _ _ (h j) (.sum fun j _ => h j)]
  have z : op 𝓦.toMatrices (Z.tens B d') (fun _ => 1) = 1 := Lin.Map.ext fun x => by simpa [one, full] using op_tens (𝓜 := 𝓦.toMatrices) Z B d' .one .one x
  let T := Polys.ofChart (Z.tens B d') (fun _ => finProdFinEquiv) (len.mul (E + 1)) (by positivity) z
  refine ⟨T, Z.sites, fun j l => op 𝓦.toMatrices Z fun _ => .single j l 1, rfl, Polys.whole_ofChart .., coe_union .., d, fun _ _ => 𝓦.on_act Z (s ..),
    fun j l j' l' x => ?_, by simpa [sum Z fun j => s j j, Matrix.sum_single_one], fun A h l x => ?_⟩
  · rw [op_op _ _ (s ..) (s ..)]; split <;> simp [*]
  have a : Adic.Admissible (ι := fun i => Fin (E + 1) × Fin (size (k i))) (κ := fun i => Fin (E + 1) × Fin (size (k i))) _ := T.admissible_mat h
  have b := (s l 0).kronecker (admissible_large len 1)
  have e j (a : Blocks.Large F) : op 𝓦.toMatrices Z (fun _ => .single j 0 1) (fun _ => Blocks.act 𝓑 a x) = _ :=
    (op_tens Z B d' (s j 0) (admissible_large len a) fun _ => x).symm
  conv_lhs => rw [show x = Blocks.act 𝓑 1 x by rw [map_one]; rfl]
  simp only [e, ← Lin.Map.sum_apply]
  rw [sum (Z.tens B d') fun j => (s j 0).kronecker (admissible_large len (blk A j l))]
  refine (op_op _ _ a b _).trans (DFunLike.congr_fun (op_congr _ _ ?_ (a.mul b T.len_poly)) _)
  filter_upwards [T.coord_monomial (fun _ => finProdFinEquiv) fun _ _ => rfl] with i c
  have m u v : T.mat (fun i => A.val (k i)) i u v = (blk A u.1 v.1).1 (k i) u.2 v.2 := (c ..).trans (by simp [T, mul_comm, add_comm])
  ext ⟨j, p⟩ ⟨j', q⟩
  by_cases n : 0 = j' <;> simp [Matrix.mul_apply, Matrix.sum_apply, Matrix.one_apply, Matrix.single_apply, m, n]
  exact (Fintype.sum_prod_type _).trans (by simp)

def remOp (b : F) (m : ℕ) : Ops F := ⟨fun n => modByMonicHom ((X - C b) ^ (m * size n)), fun h =>
  (tame_sub h (.mul (.pow _ (.blocks m)) (tame_div h b))).congr fun _ => modByMonic_eq_sub_mul_div ..⟩

theorem remOp_valued {𝓜 : Blocks F L} {f : Pol 𝓜} {Y b m} (o : On 𝓜.sitesᶜ Y) (p : 0 < m) : remOp b m • f ∈ valued Y ↔ f ∈ obeys Y b m := by
  have e := Blocks.Jet.smul_mult (A := remOp b m - 1) (b := b) (m := m) (fun _ _ => dvd_modByMonic_sub ..) f
  rw [sub_smul, one_smul] at e
  obtain ⟨D, d⟩ := (Blocks.Jet.eventually_below f).exists
  refine ⟨fun h => sub_sub_cancel _ f ▸ Submodule.sub_mem_sup h e, fun h => Blocks.Jet.valued_of_obeys o
    (by simpa using add_mem (Blocks.Jet.obeys_of_mult e) h) (Blocks.Jet.smul_below (fun n i _ => ?_) d)⟩
  exact (natDegree_modByMonic_lt _ ((monic_X_sub_C b).pow _) (ne_of_apply_ne natDegree (by simp [p.ne', (size_pos n).ne']))).trans_eq (by simp)

theorem exists_unpack (E : ℕ) {R : Set Site} (c : R.Countable) (d : Disjoint R B.sites) : ∃ (T : Polys 𝓦.toMatrices) (u : L.Map Unit (Fin (E + 1))) (V : L.Sub Unit),
    T.width = (E + 1 : ℕ) * β ∧ T.whole = ⊤ ∧ Disjoint T.sites R ∧ On (R ∪ B.sites)ᶜ V ∧ Function.Injective u ∧ u.range = V.pow _ ∧
    ∀ {Y}, On R Y → ∀ {m : ℕ}, 0 < m → ∀ b y, T.cut b (m * β) y ∈ Y ↔ poly 𝓑 (u y) ∈ obeys Y b m := by
  obtain ⟨T, Z, e, w, whole, sites, d', on, mul, sum, act⟩ := exists_units len 𝓦 pos B one E c
  obtain ⟨u, val⟩ : ∃ u : L.Map Unit (Fin (E + 1)), ∀ y j, (fun _ => u y j) = e 0 j y := ⟨(Lin.Map.ofMat (.pull (·, ()))).comp (.tuple (e 0)), by simp⟩
  have pack y : ∑ j, e j 0 (fun _ => u y j) = y := by simpa [val, mul] using congr($sum y)
  have V : On (R ∪ B.sites)ᶜ (e 0 0).range := On.compl ((on 0 0).image (Class.top _)) d'
  have V' : On (Blocks.sites 𝓑)ᶜ (e 0 0).range := On.mono V (Set.compl_subset_compl.2 Set.subset_union_right)
  have unpack {x : Fin (E + 1) → L.M} (h : ∀ j, (fun _ => x j) ∈ (e 0 0).range) j : e 0 j (∑ l, e l 0 fun _ => x l) = fun _ => x j := by
    obtain ⟨y, -, k⟩ := Lin.Map.mem_image.1 (h j); simp [mul, ← k]
  have range y : u y ∈ (e 0 0).range.pow _ := Lin.Sub.mem_pow.2 fun j => Lin.Map.mem_image.2 ⟨e 0 j y, trivial, by simp [val, mul]⟩
  refine ⟨T, u, _, w, whole, sites ▸ (Set.disjoint_union_left.1 d').1.symm.union_left d.symm, V, fun x y h => by rw [← pack x, h, pack],
    le_antisymm (Lin.Map.image_le_iff.2 fun y _ => Lin.Map.mem_preimage.2 (range y)) fun x h =>
      Lin.Map.mem_image.2 ⟨_, trivial, _root_.funext fun j => congrFun ((val ..).trans (unpack (Lin.Sub.mem_pow.1 h) j)) ()⟩, fun {Y} o m p b y => ?_⟩
  have o' : On (Blocks.sites 𝓑)ᶜ Y := On.compl o d.symm
  have keep j l {x} (h : x ∈ Y) : e j l x ∈ Y :=
    ((Adic.image_of_indep (On.indep (on j l) (On.inl o) d'.symm)).le (Lin.Map.mem_image.2 ⟨x, h, rfl⟩)).2
  have cut : T.cut b (m * β) y = ∑ j, e j 0 fun _ => (remOp b m • poly 𝓑 (u y)).val j := by
    conv_lhs => rw [← pack y, map_sum, ← T.rem_pow b (len.mul m)]
    refine (sum_congr rfl fun l _ => act (remOp b m) (IsModulus.pow b (len.mul m)).op l _).trans (Finset.sum_comm.trans (sum_congr rfl fun j _ => ?_))
    rw [← map_sum]; congr 1; ext; simp [Blocks.Jet.smul_poly]
  rw [cut, ← remOp_valued o' p, Blocks.Jet.mem_valued o']
  refine ⟨fun h j => ?_, fun h => sum_mem fun j _ => keep _ _ (h j)⟩
  obtain l | l := lt_or_ge j (E + 1)
  · exact unpack (fun j => (Blocks.Jet.poly_valued V').2 (range y) (remOp b m) j) ⟨j, l⟩ ▸ keep _ _ h
  · rw [Blocks.Jet.smul_below (A := remOp b m) (fun n i l => natDegree_modByMonic_le_left.trans_lt (by simpa)) (Blocks.Jet.poly_below (u y)) j l]; simp

end Maass.Legs.Exact
