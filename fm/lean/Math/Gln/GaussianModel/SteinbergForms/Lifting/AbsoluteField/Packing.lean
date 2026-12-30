import Gln.GaussianModel.SteinbergForms.Lifting.AbsoluteField.IsomorphicFactors

noncomputable section

namespace SteinbergForms.Lifting.Field
open Finset GaussianFoundations Maass IntegralOperators RankTwoForms.ValuedField
open RankTwoForms (ValuedField)

variable {K K' : Lin} [Tensor K] [ValuedField K] [Tensor K'] [ValuedField K'] {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] [DecidableEq α] [DecidableEq β]
  [DecidableEq γ] {U V : Set Site}

theorem exists_matMap (f : K.Map α β) (h : f.act (ball 0) ≤ ball 0) : ∃ a, matMap a = f ∧ ∀ {U}, On U f.graph → ∀ p q, a p q ∈ onSites K U := by
  refine ⟨fun p q => .mk (((Lin.Map.ofMat (.pull fun _ => q)).comp f).comp (.ofMat (.of fun v i => if i = p then v () else 0))) ?_, ?_,
    fun o p q => Class.HasMap.comp (Class.HasMap.comp (.ofMat _) o) (.ofMat _)⟩
  · grw [act_comp, act_comp, act_ofMat, act_ofMat, map_ball_le, h, map_ball_le]
  ext x q
  conv_rhs => rw [← univ_sum_single x, map_sum, Finset.sum_apply]
  exact (matMap_apply ..).trans (sum_congr rfl fun p _ => by simpa using congrArg (f · q) (funext fun i => by simp [Pi.single_apply]))

omit [DecidableEq α] [DecidableEq β] [DecidableEq γ] in
theorem matMap_comp (a : α → β → IntegralOperators K) (b : β → γ → IntegralOperators K) : (matMap b).comp (matMap a) = matMap fun p r => ∑ q, b q r * a p q := by
  ext x r
  simp only [Lin.Map.comp_apply, matMap_apply, ← Finset.sum_fn, map_sum]; simpa using sum_comm

omit [DecidableEq β] in
theorem matMap_inj {a b : α → β → IntegralOperators K} (h : matMap a = matMap b) (p q) : a p q = b p q := IntegralOperators.ext <| by
  ext v
  have := congr($h (Pi.single p (v ())) q)
  rwa [matMap_apply, matMap_apply, Fintype.sum_eq_single p, Fintype.sum_eq_single p, Pi.single_eq_same] at this <;> simp +contextual [← Pi.zero_def]

variable (K α U) in
structure Packing where
  u : α → α → IntegralOperators K
  mul (p q r s : α) : u p q * u r s = if q = r then u p s else 0
  sum : ∑ p, u p p = 1
  mem (p q : α) : u p q ∈ onSites K U

namespace Packing
variable (A : Packing K α U) (B : Packing K β U) (C : Packing K γ U) {a : α → β → IntegralOperators K} {X Y : K.Sub α}

def map (τ : Transport K K') (h : ∀ a ∈ onSites K U, τ.hom a ∈ onSites K' U) : Packing K' α U :=
  ⟨(τ.hom <| A.u · ·), fun _ _ _ _ => by simp [← map_mul, A.mul, apply_ite τ.hom], by rw [← map_sum, A.sum, map_one], fun _ _ => h _ (A.mem ..)⟩

def entry (a : α → β → IntegralOperators K) (x : α) (y : β) : IntegralOperators K := ∑ p, ∑ q, B.u q y * a p q * A.u x p

def hat (a : α → α → IntegralOperators K) : IntegralOperators K := ∑ p, ∑ q, a p q * A.u q p

theorem entry_mul (b : β → γ → IntegralOperators K) (x z) :
    ∑ y, B.entry C b y z * A.entry B a x y = A.entry C (fun p r => ∑ q, b q r * a p q) x z := by
  have k y : B.entry C b y z * A.entry B a x y = ∑ p, ∑ q, ∑ r, C.u r z * b q r * B.u y y * (a p q * A.u x p) := by
    simp only [entry, Finset.mul_sum]; simp only [sum_mul]
    refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => sum_comm.trans (sum_congr rfl fun r _ => ?_)
    simp [mul_assoc, ← mul_assoc (B.u ..) (B.u ..), B.mul]
  simp only [k]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  simp only [Finset.mul_sum, sum_mul]
  refine sum_comm.trans ((sum_congr rfl fun q _ => sum_comm.trans (sum_congr rfl fun r _ => ?_)).trans sum_comm)
  rw [← sum_mul, ← Finset.mul_sum, B.sum]; simp [mul_assoc]

theorem entry_self {a : α → α → IntegralOperators K} (o : ∀ p q, a p q ∈ onSites K Uᶜ) (x y) : A.entry A a x y = if y = x then A.hat a else 0 := by
  simp [entry, hat, (IntegralOperators.commute (A.mem ..) (o ..)).eq, mul_assoc, A.mul]

theorem entry_mem (o : ∀ p q, a p q ∈ onSites K V) (l : U ⊆ V) (x y) : A.entry B a x y ∈ onSites K V :=
  sum_mem fun _ _ => sum_mem fun _ _ => mul_mem (mul_mem (onSites_mono l (B.mem ..)) (o ..)) (onSites_mono l (A.mem ..))

def sub (X : K.Sub α) : K.Sub Unit := univ.inf fun x => (matMap fun _ p => A.u x p).preimage X

def swap : K.Map α α := matMap A.u

theorem mem_sub {v} : v ∈ A.sub X ↔ ∀ x, (fun p => val (A.u x p) v ()) ∈ X := by
  simp only [sub, Lin.Sub.mem_finsetInf, mem_univ, true_imp_iff, Lin.Map.mem_preimage]
  exact forall_congr' fun _ => iff_of_eq (congrArg (· ∈ X) (by ext; simp))

theorem sub_inf : A.sub (X ⊓ Y) = A.sub X ⊓ A.sub Y := by ext; simp [mem_sub, forall_and]
theorem sub_mono : Monotone A.sub := fun _ _ l _ m => A.mem_sub.2 (l <| A.mem_sub.1 m ·)

theorem unit_swap (w x y p) : val (A.u y p) (fun _ => A.swap w x) () = val (A.u y x) (fun _ => w p) () := by
  have k q v : val (A.u y p) (val (A.u q x) v) = val (if p = q then A.u y x else 0) v := congr(val $(A.mul y p q x) v)
  simp only [swap, matMap_apply, ← Finset.sum_fn, map_sum, k]
  rw [Fintype.sum_eq_single p fun q z => by simp [z.symm]]; simp

@[simp] theorem swap_swap (w) : A.swap (A.swap w) = w := funext fun x => by
  rw [swap, matMap_apply]; simp only [show matMap A.u = A.swap from rfl, unit_swap]; simpa using congr(val $A.sum (fun _ => w x) ())

theorem mem_iff (o : On Uᶜ X) {w} : w ∈ X ↔ A.swap w ∈ (A.sub X).pow α := by
  simp only [Lin.Sub.mem_pow, mem_sub, unit_swap]
  refine ⟨fun m x y => ?_, fun h => ?_⟩
  · obtain ⟨φ, e⟩ := exists_toOp K
    rw [← e (val _)]
    exact Laurent.Op.apply_mem (On.indep o (X := X) (show On U (SteinbergRankThree.Bundles.DeFinettiTheory.toMap (φ _)).graph from (e _).symm ▸ A.mem y x) disjoint_compl_left) m
  convert sum_mem (t := univ) fun x _ => h x x
  ext p; simpa using congr(val $A.sum (fun _ => w p) ()).symm

theorem image_swap (o : On Uᶜ X) : A.swap.image X = (A.sub X).pow α :=
  Lin.Sub.ext fun w => Lin.Map.mem_image.trans ⟨fun ⟨_, m, e⟩ => e ▸ (A.mem_iff o).1 m, fun m => ⟨A.swap w, (A.mem_iff o).2 (by rwa [swap_swap]), A.swap_swap w⟩⟩

theorem rk_sub (o : On Uᶜ X) : Fintype.card α * rk (A.sub X) = rk X := by
  have : rk (A.swap.image X) = rk X := (Lin.Map.rk_image_le ..).antisymm ((rk_mono fun w m => Lin.Map.mem_image.2
    ⟨_, Lin.Map.mem_image.2 ⟨w, m, rfl⟩, A.swap_swap w⟩).trans (Lin.Map.rk_image_le ..))
  simpa [A.image_swap o]

theorem sub_pow {X : K.Sub Unit} (o : On Uᶜ X) : A.sub (X.pow α) = X := Lin.Sub.ext fun v => by
  simp only [mem_sub, Lin.Sub.mem_pow]
  refine ⟨fun h => ?_, fun m x p => image_le_of_on (A.mem x p) o (Lin.Map.mem_image.2 ⟨v, m, rfl⟩)⟩
  convert sum_mem (t := univ) fun x _ => h x x
  simpa using congr(val $A.sum v).symm

theorem sub_sup [Nonempty α] (o : On Uᶜ X) (p : On Uᶜ Y) : A.sub (X ⊔ Y) = A.sub X ⊔ A.sub Y := by
  have := A.image_swap (Class.sup _ o p)
  rw [Lin.Map.image_sup, A.image_swap o, A.image_swap p, ← Lin.Sub.pow_sup] at this
  exact Lin.Sub.ext fun v => by simpa only [Lin.Sub.mem_pow, forall_const] using SetLike.ext_iff.1 this.symm fun _ => v ()

theorem unit_hat {a : α → α → IntegralOperators K} (o : ∀ p q, a p q ∈ onSites K Uᶜ) (v x) :
    (fun p => val (A.u x p) (val (A.hat a) v) ()) = matMap a fun p => val (A.u x p) v () := funext fun q => by
  have : A.u x q * A.hat a = ∑ p, a p q * A.u x p := by simp [hat, Finset.mul_sum, (IntegralOperators.commute (A.mem ..) (o ..)).left_comm, A.mul]
  simpa using congr(val $this v ())

theorem iso {a b : α → α → IntegralOperators K} (o : ∀ p q, a p q ∈ onSites K Uᶜ) (p : ∀ p q, b p q ∈ onSites K Uᶜ) (h : ∀ w ∈ X, matMap b (matMap a w) = w) :
    Iso (A.hat a) (A.hat b) (A.sub X) (A.sub ((matMap a).image X)) := by
  have k {a b : α → α → IntegralOperators K} {X Y : K.Sub α} (o : ∀ p q, a p q ∈ onSites K Uᶜ) (p : ∀ p q, b p q ∈ onSites K Uᶜ) (h : ∀ w ∈ X, matMap a w ∈ Y ∧ matMap b (matMap a w) = w)
      v (m : v ∈ A.sub X) : val (A.hat a) v ∈ A.sub Y ∧ val (A.hat b) (val (A.hat a) v) = v := by
    rw [mem_sub] at m ⊢
    have e v : ∑ x, val (A.u x x) v () = v () := by simpa using congr(val $A.sum v ())
    exact ⟨fun x => A.unit_hat o v x ▸ (h _ (m x)).1, funext fun _ => (e _).symm.trans (.trans (sum_congr rfl fun x _ =>
      congrFun ((A.unit_hat p _ x).trans (A.unit_hat o v x ▸ (h _ (m x)).2)) x) (e v))⟩
  refine ⟨k o p fun w m => ⟨Lin.Map.mem_image.2 ⟨w, m, rfl⟩, h w m⟩, k p o fun _ n => ?_⟩
  obtain ⟨w, m, rfl⟩ := Lin.Map.mem_image.1 n
  rw [h w m]; exact ⟨m, rfl⟩

omit [DecidableEq α] [DecidableEq β] in
theorem _root_.SteinbergForms.Lifting.Field.Transport.matMap (τ : Transport K K') : τ.emb.onMap (matMap a) = matMap (τ.hom <| a · ·) := by
  simp [Field.matMap, blockMap, τ.val_hom]

theorem sub_map (τ : Transport K K') (h) : (A.map τ h).sub (τ.emb X) = τ.emb (A.sub X) := by simp [sub, τ.matMap, map]

omit [DecidableEq α] [DecidableEq β] in
theorem _root_.SteinbergForms.Lifting.Field.hasMap_matMap {C : Class K} (h : ∀ p q, C.HasMap (val (a p q))) : C.HasMap (matMap a) :=
  .comp (.comp (.ofMat _) (.sum fun p _ => .sum fun q _ => .comp (.comp (.ofMat _) (h ..)) (.ofMat _))) (.ofMat _)

theorem sub_mem {C : Class K} (u : ∀ p q, C.HasMap (val (A.u p q))) (o : C X) : C (A.sub X) :=
  Class.finsetInf _ fun _ _ => (hasMap_matMap fun _ _ => u ..).preimage o

end Packing
end SteinbergForms.Lifting.Field
