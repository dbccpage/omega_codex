import Gln.GaussianModel.SteinbergForms.Cycles.LineBundles.FactorwiseInequality
import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.Matrix
import Gln.GaussianModel.MaassForms.RichFields.UltraproductRepresentatives
import Gln.GaussianModel.MaassForms.RichFields.UltralimitMaps

noncomputable section
namespace SteinbergForms.Twigs
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology
open GaussianFoundations.Laurent (Op unit_fun_eq)

variable {K L : Lin} {a b c a' b' : Type} [Fintype a] [Fintype b] [Fintype c] [Fintype a'] [Fintype b'] {U : Set Site} {P : Class K} {x y : Op K}

def ops (P : Class K) : Subring (Op K) :=
  have mul {x y : Op K} (a : P x.graph) (b : P y.graph) : P (x * y).graph := Op.graph_mul ▸ P.relComp a b
  have one : P (1 : Op K).graph := by simp [Op.graph_one]
  have add {x y : Op K} (a : P x.graph) (b : P y.graph) : P (x + y).graph :=
    Op.graph_add ▸ P.relComp P.relOfMat (P.relComp (P.relProd a b) P.relOfMat)
  have neg : P (-1 : Op K).graph := by rw [show (-1 : Op K).graph = relOfMat (-1) from rel_ext (by simp [unit_fun_eq])]; simp
  { carrier := {x | P x.graph}, mul_mem' := mul, one_mem' := one, add_mem' := add, zero_mem' := by simpa using add neg one,
    neg_mem' h := by simpa using mul neg h }

@[simp] theorem mem_ops : x ∈ ops P ↔ P x.graph := .rfl

theorem op_mul (a : P x.graph) (b : P y.graph) : P (x * y).graph := (ops P).mul_mem a b
theorem op_add (a : P x.graph) (b : P y.graph) : P (x + y).graph := (ops P).add_mem a b
theorem op_sub (a : P x.graph) (b : P y.graph) : P (x - y).graph := (ops P).sub_mem a b
theorem op_neg (a : P x.graph) : P (-x).graph := (ops P).neg_mem a
@[simp] theorem op_zero : P (0 : Op K).graph := (ops P).zero_mem
@[simp] theorem op_one : P (1 : Op K).graph := (ops P).one_mem
theorem op_sum {α : Type*} {s : Finset α} {x : α → Op K} (h : ∀ a, P (x a).graph) : P (∑ a ∈ s, x a).graph := (ops P).sum_mem fun a _ => h a

theorem op_inv {u : (Op K)ˣ} (h : P u.1.graph) : P u⁻¹.1.graph := by
  convert P.relSymm h
  refine rel_ext fun _ _ => ?_
  simp only [rel_relSymm, Op.rel_graph]; constructor <;> intro h <;> simp [← h, ← Op.mul_apply]

theorem range_mem (h : P x.graph) : P x.range := P.map h

theorem ker_mem (h : P x.graph) : P x.ker := P.comap h

abbrev row {R : Type*} (y : b → R) : Matrix Unit b R := .of fun _ => y

def twist {R : Type*} [Mul R] (f : Matrix a b R) (y : c → R) : Matrix a (b × c) R := .of fun p q => f p q.1 * y q.2

open Classical in
def matGraph (f : Matrix a b (Op K)) : K.Sub (b ⊕ a) := Op.null fun p => Sum.elim (f p) fun q => if p = q then -1 else 0

theorem rel_matGraph {f : Matrix a b (Op K)} {v w} : (matGraph f).Rel v w ↔ (fun p => ∑ q, f p q (v q)) = w := by
  classical simp [matGraph, Lin.Sub.Rel, DFunLike.ite_apply, funext_iff, add_neg_eq_zero]

def mat (f : Matrix a b (Op K)) : K.Map b a := ⟨fun v p => ∑ q, f p q (v q), matGraph f, fun _ _ => rel_matGraph⟩

section
variable (f : Matrix a b (Op K))

@[simp] theorem mat_apply (v) : mat f v = fun p => ∑ q, f p q (v q) := rfl

theorem graph_mat : (mat f).graph = matGraph f := rel_ext (by simp [rel_matGraph])

theorem mat_mul (g : Matrix b c (Op K)) : mat (f * g) = (mat f).comp (mat g) := by ext; simpa [Matrix.mul_apply] using Finset.sum_comm

@[simp] theorem mat_zero : mat (0 : Matrix a b (Op K)) = 0 := by ext; simp

@[simp] theorem mat_one [DecidableEq a] : mat (1 : Matrix a a (Op K)) = 1 := by ext; simp [Matrix.one_apply, DFunLike.ite_apply]

theorem mat_single [DecidableEq b] (q v p) : mat f (Pi.single q v) p = f p q v := by simp [Pi.single_apply, apply_ite]

theorem mat_injective : Function.Injective (mat : Matrix a b (Op K) → _) := fun f g h => by classical ext; simp only [← mat_single, h]

variable {f} in
theorem hasMap_mat (h : ∀ p q, P (f p q).graph) : P.HasMap (mat f) := by
  rw [Class.HasMap, graph_mat]
  exact Op.null_mem fun p => Sum.rec (h p) fun q => by dsimp; split; exacts [(ops P).neg_mem (one_mem _), (ops P).zero_mem]

theorem exists_mat {g : K.Map b a} (h : P.HasMap g) : ∃ f, mat f = g ∧ ∀ p q, P (f p q).graph := by
  classical
  let e (p q) := (Lin.Map.ofMat (.pull fun _ : Unit => p)).comp (g.comp (.ofMat (.of fun (v : Unit → _) r => if r = q then v () else 0)))
  choose f k using fun p q => (Op.exists_graph (Γ := (e p q).graph)).2 (by simp)
  refine ⟨.of f, ?_, fun p q => (k p q).symm ▸ (Class.HasMap.ofMat _).comp (h.comp (.ofMat _))⟩
  have h (p q v) : f p q v = g (Pi.single q v) p := (Op.rel_graph.1 (k p q ▸ Lin.Map.rel_graph (x := fun _ => v).2 rfl)).trans (by simp [e, ← Pi.single_apply])
  ext v p; simp [h, ← Finset.sum_apply, ← map_sum, Finset.univ_sum_single]

theorem onMap_mat (φ : Hom K L) : φ.onMap (mat f) = mat (f.map (Op.mapHom φ)) := Lin.Map.graph_injective <| by
  simp only [← Hom.map_graph, graph_mat, matGraph, Op.null, Hom.map_inter, Hom.map_relPreimage, Hom.map_comap, Lax.map_bot, ← Op.graph_map,
    ← Op.mapHom_apply]
  congr! with p (q | q); simp only [Sum.elim_inr, apply_ite (Op.mapHom φ), map_neg, _root_.map_one, map_zero]

theorem ker_le_mul (g : Matrix b c (Op K)) : (mat g).ker ≤ (mat (f * g)).ker := fun v m => by
  rw [Lin.Map.mem_preimage, mat_mul, Lin.Map.comp_apply, mem_bot.1 (Lin.Map.mem_preimage.1 m), map_zero]; exact zero_mem _

variable {f} in
theorem range_le_pow {B : K.Sub Unit} : (mat f).range ≤ B.pow a ↔ ∀ p q, (f p q).range ≤ B := by
  classical
  refine ⟨fun h p q z m => ?_, fun h => Lin.Map.image_le_iff.2 fun v _ => Lin.Map.mem_preimage.2 (mem_pow.2 fun p => ?_)⟩
  · obtain ⟨t, e⟩ := Op.mem_range.1 m
    simpa only [mat_single, e] using mem_pow.1 (h (Lin.Map.mem_image.2 ⟨Pi.single q t, trivial, rfl⟩)) p
  convert sum_mem (t := .univ) fun q _ => h p q (x := fun _ => f p q (v q)) (by simp); simp

theorem range_submatrix_le (e : c → b) : (mat (f.submatrix id e)).range ≤ (mat f).range := by
  classical
  rw [show f.submatrix id e = f * (1 : Matrix b b (Op K)).submatrix id e by ext1; simp [Matrix.mul_apply, Matrix.one_apply], mat_mul, Lin.Map.range,
    Lin.Map.image_comp]
  exact Lin.Map.image_mono _ le_top

def marking₂ [Ranked K] : ℝ := rk (mat f).range

@[simp] theorem matrixRank_eq_zero_iff [Ranked K] : marking₂ f = 0 ↔ f = 0 :=
  ⟨fun h => mat_injective (Lin.Map.ext fun v => by rw [mat_zero]; exact (rk_eq_zero.1 h).le (Lin.Map.mem_image.2 ⟨v, trivial, rfl⟩)), fun h => by simp [h, marking₂]⟩

theorem matrixRank_map [Ranked K] [Ranked L] (φ : Emb K L) : marking₂ (f.map (Op.mapHom φ.toHom)) = marking₂ f := by
  rw [marking₂, marking₂, ← φ.rk_eq, ← onMap_mat, Hom.map_image, Lax.map_top]

@[simp] theorem range_mat_unit (f : Matrix Unit Unit (Op K)) : (mat f).range = (f () ()).range := by
  ext; simp [unit_fun_eq, Laurent.exists_unit_fun]

@[simp] theorem matrixRank_unit_eq_norm [Ranked K] (f : Matrix Unit Unit (Op K)) : marking₂ f = ‖f () ()‖ := by simp [marking₂]

end

variable [Tensor K]

theorem commute (h : On U x.graph) (k : On Uᶜ y.graph) : Commute x y := (Op.tensor (Op.apart_iff.2 (On.indep_compl h k))).1

theorem apply_mem {Q : K.Sub Unit} {v} (i : Indep Q x.graph) (h : (fun _ => v) ∈ Q) : (fun _ => x v) ∈ Q := Op.apply_mem i h

theorem exists_kron {f : Matrix a b (Op K)} {g : Matrix a' b' (Op K)} {N B N' B' : K.Sub Unit} (h : B.pow a ≤ (mat f).image (N.pow b))
    (k : B'.pow a' ≤ (mat g).image (N'.pow b')) (o : ∀ p q, On U (f p q).graph) (o' : ∀ p q, On Uᶜ (g p q).graph) (n : On U N) (n' : On Uᶜ N')
    (m : On Uᶜ B') {z} (l : z ∈ (B ⊓ B').pow (a × a')) : ∃ t ∈ (N ⊓ N').pow (b × b'), ∀ p, ∑ q, (f p.1 q.1 * g p.2 q.2) (t q) = z p := by
  replace o : On U (mat f).graph := hasMap_mat o
  replace o' : On Uᶜ (mat g).graph := hasMap_mat o'
  simp only [mem_pow, Lin.Sub.mem_inf] at l
  choose s u e using fun p' => Lin.Map.mem_image.1 ((image_inf_pow (f := mat f) (B := N.pow b) (Z := B') (by sites) (by sites)).ge
    (x := fun p => z (p, p')) ⟨h (by simp [l]), by simp [l]⟩)
  simp only [mem_pow, Lin.Sub.mem_inf] at u
  choose t v d using fun q => Lin.Map.mem_image.1 ((image_inf_pow (f := mat g) (B := N'.pow b') (Z := N) (by sites) (by sites)).ge
    (x := fun p' => s p' q) ⟨k (by simp [u]), by simp [u]⟩)
  simp only [mem_pow, Lin.Sub.mem_inf, mat_apply, funext_iff] at v d e
  exact ⟨fun q => t q.1 q.2, by simp [v], by simp [Fintype.sum_prod_type, ← map_sum, d, e]⟩

theorem exists_mat_off {k : SubField K} {g : K.Map b a} {W : Set Site} (h : k.HasMap g) (u : U.Countable) (w : W.Countable) (d : Disjoint U W) :
    ∃ (s : Equiv.Perm Site) (f : Matrix a b _), (∀ t ∈ W, s t = t) ∧ mat f = (perm s).onMap g ∧ ∀ p q, k (f p q).graph ∧ On Uᶜ (f p q).graph := by
  obtain ⟨Z, z, o⟩ := exists_on g.graph
  obtain ⟨s, e, j⟩ := exists_perm_disjoint w z u d
  obtain ⟨f, m⟩ := exists_mat (P := k.toClass ⊓ On Uᶜ) (g := (perm s).onMap g)
    (by rw [Class.HasMap, ← Hom.map_graph]; exact ⟨k.perm_mem s h, On.compl (On.image o s) j⟩)
  exact ⟨s, f, e, m⟩

theorem exists_mat_eq [Complete K] {k : SubField K} {A : K.Sub b} {B : K.Sub a} (r : k.Rich) (u : U.Countable) (x : k A) (y : k B) (o : On Uᶜ A)
    (q : On Uᶜ B) (e : rk A + rk B = Nat.card b) : ∃ f, (mat f).ker = A ∧ (mat f).range = B ∧ ∀ p q, k (f p q).graph ∧ On Uᶜ (f p q).graph := by
  obtain ⟨g, h, i, j⟩ := r.exists_map x y e
  obtain ⟨W, l, w, o⟩ := On.exists_countable o
  obtain ⟨Z, m, z, q⟩ := On.exists_countable q
  obtain ⟨s, f, e, n, h⟩ := exists_mat_off h u (w.union z) (by sites)
  exact ⟨f, by simpa [n, ← i] using On.fixed (On.inl o) e, by simpa [n, ← j] using On.fixed (On.inr q) e, h⟩

theorem exists_rk_off [Complete K] {k : SubField K} (r : k.Rich) (u : U.Countable) {t : ℝ} (p : 0 ≤ t) (l : t ≤ Nat.card a) :
    ∃ A : K.Sub a, k A ∧ On Uᶜ A ∧ rk A = t :=
  have ⟨A, m, _, _, e⟩ := r.exists_between (ι := a) (t := t) k.bot k.top bot_le (by simpa [rk_bot]) (by rwa [rk_top])
  have ⟨g, o⟩ := exists_on_compl u A
  ⟨_, k.perm_mem g m, o, by simpa⟩

theorem exists_general_off [Complete K] {k : SubField K} {A N : K.Sub a} {t : ℝ} (r : k.Rich) (u : U.Countable) (x : old k A) (n : k N) (o : On Uᶜ A)
    (q : On Uᶜ N) (p : 0 ≤ t) (l : t ≤ rk N) : ∃ C, k C ∧ On Uᶜ C ∧ C ≤ N ∧ rk C = t ∧ exc C A = min t (exc N A) := by
  obtain ⟨C, c, l, e, h⟩ := r.exists_general (fun _ : Unit => x) n p l
  obtain ⟨g, f, o⟩ := exists_perm_off_family u (X := ![A, N]) (by simp [o, q]) fun _ : Unit => C
  have x : perm g A = A := f 0
  exact ⟨_, k.perm_mem g c, o (), ((perm g).mono l).trans (f 1).le, by simpa, by rw [← h (), ← (perm g).excess_hom_eq C, x]⟩

theorem exists_mat_range [Complete K] {k : SubField K} {B : K.Sub a} (r : k.Rich) (u : U.Countable) (y : k B) (q : On Uᶜ B) (l : rk B ≤ Nat.card b) :
    ∃ f : Matrix a b _, (mat f).range = B ∧ ∀ p q, k (f p q).graph ∧ On Uᶜ (f p q).graph :=
  have ⟨A, x, o, e⟩ := exists_rk_off (a := b) r u (sub_nonneg.2 l) (by simp)
  (exists_mat_eq r u x y o q (by simp [e])).imp fun _ h => h.2

theorem exists_section [Complete K] {k : SubField K} {f : K.Map b a} (r : k.Rich) (h : k.HasMap f) :
    ∃ g : K.Map a b, k.HasMap g ∧ ∀ z ∈ f.range, f (g z) = z := by
  obtain ⟨C, c, i⟩ := r.exists_isCompl (le_baseConstantPart (h.preimage k.bot))
  obtain ⟨g, m, l, -⟩ := r.exists_extension (R := (f.graph ⊓ C.comap .fst).relSymm) (k.relSymm (k.inf h (k.comap c)))
    (bot_unique fun x m => i.inf_eq_bot.le (by simpa using mem_comap_inr.1 m))
  refine ⟨g, m, fun z m => ?_⟩
  rw [Lin.Map.range, ← i.sup_eq_top, f.image_sup, f.image_preimage, inf_bot_eq, bot_sup_eq] at m
  obtain ⟨x, m, e⟩ := Lin.Map.mem_image.1 m
  rwa [Lin.Map.rel_graph.1 (rel_le_iff.1 l z x (by simp [m, e]))]

theorem exists_mul_eq [Complete K] {k : SubField K} {f : Matrix a b (Op K)} {g : Matrix a c (Op K)} (r : k.Rich) (x : ∀ p q, k (f p q).graph)
    (y : ∀ p q, k (g p q).graph) (l : (mat g).range ≤ (mat f).range) : ∃ h : Matrix b c (Op K), f * h = g ∧ ∀ p q, k (h p q).graph := by
  obtain ⟨s, m, e⟩ := exists_section r (hasMap_mat x)
  refine (exists_mat (m.comp (hasMap_mat y))).imp fun h n => ⟨mat_injective ?_, n.2⟩
  rw [mat_mul, n.1]; exact Lin.Map.ext fun z => e _ (l (Lin.Map.mem_image.2 ⟨z, trivial, rfl⟩))

variable {E : ℕ → Lin} [∀ i, Tensor (E i)] {𝒰 : Ultrafilter ℕ}

variable (𝒰) in
def limOp : (∀ i, Op (E i)) →+* Op (FieldUltraproduct 𝒰 E) :=
  have h (x : ∀ i, Op (E i)) := (Op.exists_graph (Γ := ulim 𝒰 fun i => (x i).graph)).2 (by rw [← ultralimit_map₂, ← ultralimit_comap]; simp)
  .mk' ⟨⟨fun x => (h x).choose, Op.graph_inj.1 (by rw [(h _).choose_spec]; simp [Op.graph_one])⟩,
    fun x y => Op.graph_inj.1 (by rw [Op.graph_mul, (h x).choose_spec, (h y).choose_spec, (h _).choose_spec]; simp [Op.graph_mul])⟩
    fun x y => Op.graph_inj.1 (by
      dsimp only [MonoidHom.coe_mk, OneHom.coe_mk]
      rw [Op.graph_add, (h x).choose_spec, (h y).choose_spec, (h _).choose_spec]; simp [Op.graph_add])

theorem graph_limOp (x : ∀ i, Op (E i)) : (limOp 𝒰 x).graph = ulim 𝒰 fun i => (x i).graph := Exists.choose_spec (p := fun y : Op _ => y.graph = _) _

theorem limOp_congr {x y : ∀ i, Op (E i)} (h : ∀ᶠ i in 𝒰, x i = y i) : limOp 𝒰 x = limOp 𝒰 y := by
  rw [← Op.graph_inj, graph_limOp, graph_limOp]; exact ultralimit_congr₄ (by simpa)

theorem on_limOp {x : ∀ i, Op (E i)} (h : ∀ᶠ i in 𝒰, On U (x i).graph) : On U (limOp 𝒰 x).graph := graph_limOp x ▸ on_ultralimit h

theorem mem_limOp {F : ∀ i, SubField (E i)} {x : ∀ i, Op (E i)} (h : ∀ i, F i (x i).graph) : SubField.uprod 𝒰 F (limOp 𝒰 x).graph :=
  graph_limOp x ▸ SubField.uprod_ultralimit (.of_forall h)

theorem tendsto_norm_limOp (x : ∀ i, Op (E i)) : Tendsto (fun i => ‖x i‖) 𝒰 (𝓝 ‖limOp 𝒰 x‖) := by
  simpa only [← Op.rk_range, Op.range, graph_limOp, ultralimit_map₂] using tendsto_rk_ultralimit 𝒰 fun i => (x i).range

theorem limOp_eq_iff {x y : ∀ i, Op (E i)} : limOp 𝒰 x = limOp 𝒰 y ↔ Tendsto (fun i => ‖x i - y i‖) 𝒰 (𝓝 0) := by
  simpa only [← Op.graph_inj, graph_limOp, ultralimit_eq_iff, Op.dist_graph, smul_eq_mul, mul_zero] using
    tendsto_const_smul_iff₀ (c := (2 : ℝ)) (a := (0 : ℝ)) (l := (𝒰 : Filter ℕ)) (f := fun i => ‖x i - y i‖) two_ne_zero

variable (𝒰) in
def limMat (f : ∀ i, Matrix a b (Op (E i))) : Matrix a b (Op (FieldUltraproduct 𝒰 E)) := .of fun p q => limOp 𝒰 (f · p q)

theorem mat_limMat (f : ∀ i, Matrix a b (Op (E i))) : mat (limMat 𝒰 f) = ultralimitMap 𝒰 fun i => mat (f i) := Lin.Map.graph_injective <| by
  simp only [← ultralimit_graph, graph_mat, matGraph, Op.null, ultralimit_inter, ultralimit_relPreimage, ultralimit_comap, ultralimit_bot, ← graph_limOp]
  congr! with p (q | q)
  dsimp only [Sum.elim_inr]; split
  exacts [((limOp 𝒰).map_neg 1 |>.trans (by simp)).symm, (map_zero _).symm]

omit [Fintype a] [Fintype c] in
theorem limMat_mul (f : ∀ i, Matrix a b (Op (E i))) (g : ∀ i, Matrix b c (Op (E i))) : limMat 𝒰 (fun i => f i * g i) = limMat 𝒰 f * limMat 𝒰 g := by
  ext1; simp only [limMat, Matrix.mul_apply, Matrix.of_apply, ← map_mul, ← map_sum]; congr 1; ext1; simp

theorem tendsto_matrixRank_limMat (f : ∀ i, Matrix a b (Op (E i))) : Tendsto (fun i => marking₂ (f i)) 𝒰 (𝓝 (marking₂ (limMat 𝒰 f))) := by
  simpa [marking₂, mat_limMat] using tendsto_rk_ultralimit 𝒰 fun i => (mat (f i)).range

theorem ker_limMat (f : ∀ i, Matrix a b (Op (E i))) : (mat (limMat 𝒰 f)).ker = ulim 𝒰 fun i => (mat (f i)).ker := by simp [mat_limMat]

theorem exists_limOp [∀ i, Complete (E i)] {F : ∀ i, SubField (E i)} (r : ∀ i, (F i).Rich) {x : Op (FieldUltraproduct 𝒰 E)} (m : SubField.uprod 𝒰 F x.graph)
    (u : U.Countable) (o : On Uᶜ x.graph) : ∃ y, limOp 𝒰 y = x ∧ ∀ i, F i (y i).graph ∧ On Uᶜ (y i).graph := by
  obtain ⟨g, _, c, e⟩ := exists_ultralimitMap r (hasMap_mat (f := row fun _ : Unit => x) fun _ _ => m)
  choose f k n using fun i => exists_mat (c i)
  obtain rfl := funext k
  rw [← mat_limMat] at e
  replace e : limOp 𝒰 (f · () ()) = x := congr($(mat_injective e) () ())
  obtain ⟨W, l, w, o⟩ := On.exists_countable o
  obtain ⟨Z, z, q⟩ := Site.exists_large (eventually_countable_forall.2 fun i => eventually_on (f i () ()).graph)
  obtain ⟨s, h, d⟩ := exists_perm_disjoint w z u (by sites)
  exact ⟨fun i => s • f i () (), Op.graph_inj.1 (.trans (by simp [← e, graph_limOp]) (On.fixed o h)), fun i => by simp [n, On.compl (On.image (q i) s) d]⟩

end SteinbergForms.Twigs
