import Gln.GaussianModel.Ramanujan.Lifting.Koszul
import Gln.GaussianModel.Ramanujan.Lifting.Lattice
import Gln.GaussianModel.Ramanujan.Laminations.Operators.Defs
import Gln.GaussianModel.Ramanujan.Variety.Constructions

noncomputable section

namespace RamanujanBound.Lift
open CategoryTheory Limits Variety TensorProduct
open scoped PowerSeries

attribute [local instance] Abelian.hasFiniteBiproducts

variable {k : Type} [Field k] {P : Variety k} {𝒜 : P.Alg} {C : Type} [SmallCategory C] [Abelian C] {a b c a' b' g : P.G}

abbrev under (M : GrMod 𝒜.deg C) : P.Sheaf C where
  obj := M.obj
  act a b := (M.act a b).comp (algebraMap P.A 𝒜.B).toAddMonoidHom
  act_of_ne hx := M.act_of_ne (𝒜.algebraMap_mem hx)
  act_one := by simp
  act_mul c y hx e := by simp [M.act_mul c _ (𝒜.algebraMap_mem hx) e]

abbrev underMap {M N : GrMod 𝒜.deg C} (f : M ⟶ N) : under M ⟶ under N := ⟨f.app, fun _ _ _ => f.comm ..⟩

theorem act_central (M : GrMod 𝒜.deg C) (e : b - a = b' - a') (z : 𝒜.B) (x : P.A) :
    M.act a a' z ≫ (under M).act a' b' x = (under M).act a b x ≫ M.act b b' z := by
  induction x using P.O.induction with
  | add x y h h' => simp only [map_add, Preadditive.comp_add, Preadditive.add_comp, h, h']
  | mem g x hx =>
    obtain rfl | n := eq_or_ne g (b - a)
    · exact (M.act_comp' (e ▸ 𝒜.algebraMap_mem hx) ..).trans ((congrArg _ (Algebra.commutes ..)).trans (M.act_comp (𝒜.algebraMap_mem hx) ..).symm)
    · rw [(under M).act_of_ne hx (mt eq_sub_iff_add_eq.2 n), (under M).act_of_ne hx (mt eq_sub_iff_add_eq.2 (e ▸ n))]; simp

abbrev twists (M : GrMod 𝒜.deg C) : P.Sheaf (GrMod 𝒜.deg C) where
  obj := M.twist
  act a b := .mk' (fun x => ⟨fun δ => (under M).act (δ + a) (δ + b) x, fun _ _ z => act_central M (by simp) z x⟩) fun _ _ => GrMod.hom_ext fun _ => map_add ..
  act_of_ne hx n := GrMod.hom_ext fun δ => (under M).act_of_ne hx (by simpa [add_left_comm _ δ])
  act_one _ := GrMod.hom_ext fun _ => (under M).act_one _
  act_mul _ y hx e := GrMod.hom_ext fun δ => (under M).act_mul _ y hx (by simpa [add_left_comm _ δ])

variable [Linear k⟦X⟧ C]

class Lin (M : GrMod 𝒜.deg C) : Prop where
  out (a b : P.G) (c : k) (x : 𝒜.B) : M.act a b (c • x) = algebraMap k k⟦X⟧ c • M.act a b x

variable (M : GrMod 𝒜.deg C) {N : GrMod 𝒜.deg C} [Lin M] {W : C} {I : Ideal (P.extend k⟦X⟧).A} {y : k⟦X⟧ ⊗[k] P.A}

variable {M} in
theorem Lin.of_epi (q : M ⟶ N) [Epi q] : Lin N := ⟨fun a b c x => by
  rw [← cancel_epi (q.app a), Linear.comp_smul, ← q.comm, ← q.comm, Lin.out, Linear.smul_comp]⟩

def act (a b : P.G) : k⟦X⟧ ⊗[k] P.A →ₗ[k⟦X⟧] (M.obj a ⟶ M.obj b) :=
  letI : Module k (M.obj a ⟶ M.obj b) := .compHom _ (algebraMap k k⟦X⟧)
  haveI : IsScalarTower k k⟦X⟧ (M.obj a ⟶ M.obj b) := .of_algebraMap_smul fun _ _ => rfl
  LinearMap.liftBaseChange _ ⟨(under M).act a b, fun c x => (congrArg _ ((Algebra.linearMap P.A 𝒜.B).map_smul_of_tower c x)).trans (Lin.out ..)⟩

theorem act_tmul (l : k⟦X⟧) (x : P.A) : act M a b (l ⊗ₜ x) = l • (under M).act a b x := rfl

variable {M} in
@[reassoc] theorem act_comm [Lin N] (f : M ⟶ N) (y) : act M a b y ≫ f.app b = f.app a ≫ act N a b y := by
  induction y <;> simp [act_tmul, *]

theorem act_central' (e : b - a = b' - a') (z : 𝒜.B) (y) : M.act a a' z ≫ act M a' b' y = act M a b y ≫ M.act b b' z := by
  induction y with
  | tmul l x => rw [act_tmul, act_tmul, Linear.comp_smul, Linear.smul_comp, act_central M e]
  | _ => simp [*]

@[elab_as_elim] theorem deg_induction {H : k⟦X⟧ ⊗[k] P.A → Prop} (h : y ∈ (P.extend k⟦X⟧).deg g) (tmul : ∀ l, ∀ x ∈ P.deg g, H (l ⊗ₜ x))
    (add : ∀ y z, H y → H z → H (y + z)) : H y := by
  obtain ⟨y, rfl⟩ := h
  induction y using TensorProduct.induction_on with
  | zero => simpa using tmul 0 0 (zero_mem _)
  | tmul l x => exact tmul l x x.2
  | add _ _ a b => rw [map_add]; exact add _ _ a b

theorem act_of_ne (h : y ∈ (P.extend k⟦X⟧).deg g) (n : g + a ≠ b) : act M a b y = 0 :=
  deg_induction h (fun l x hx => by rw [act_tmul, (under M).act_of_ne hx n, smul_zero]) (by simp +contextual)

theorem act_mul (h : y ∈ (P.extend k⟦X⟧).deg (c - b)) (r) : act M a c (y * r) = act M a b r ≫ act M b c y := by
  refine deg_induction h (fun l x hx => ?_) (by simp +contextual [add_mul])
  induction r with
  | tmul l' x' => simp only [Algebra.TensorProduct.tmul_mul_tmul, act_tmul, Linear.smul_comp, Linear.comp_smul, mul_smul, ← (under M).act_comp' hx]
  | _ => simp [mul_add, *]

variable {M}

def Kills (I : Ideal (P.extend k⟦X⟧).A) (f : M.obj b ⟶ W) : Prop := ∀ y ∈ I, ∀ a, act M a b y ≫ f = 0

variable {ι : Type} [Fintype ι] {s : ι → (P.extend k⟦X⟧).Form} {d : ι → P.G}

theorem kills_iff (hs : Ideal.span (.range fun i => (s i).val) = I) (hd : ∀ i, (s i).deg = b - d i) {f : M.obj b ⟶ W} :
    Kills I f ↔ ∀ i, act M (d i) b (s i).val ≫ f = 0 := by
  subst hs
  refine ⟨fun h i => h _ (Ideal.subset_span ⟨i, rfl⟩) _, fun h y m a => ?_⟩
  obtain ⟨r, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 m
  rw [map_sum, Preadditive.sum_comp]
  exact Finset.sum_eq_zero fun i _ => by rw [mul_comm, act_mul M (hd i ▸ (s i).mem), Category.assoc, h, comp_zero]

structure IsQuot (I : Ideal (P.extend k⟦X⟧).A) (q : M ⟶ N) (b : P.G) : Prop where
  epi : Epi (q.app b)
  kills : Kills I (q.app b)
  desc {W : C} {f : M.obj b ⟶ W} : Kills I f → ∃ f', q.app b ≫ f' = f

theorem isQuot_iff (hs : Ideal.span (.range fun i => (s i).val) = I) (hd : ∀ i, (s i).deg = b - d i) {q : M ⟶ N} :
    IsQuot I q b ↔ Epi (q.app b) ∧ Exact (biproduct.desc fun i => act M (d i) b (s i).val) (q.app b) := by
  have z {W} {f : M.obj b ⟶ W} : Kills I f ↔ (biproduct.desc fun i => act M (d i) b (s i).val) ≫ f = 0 :=
    (kills_iff hs hd).trans ⟨fun h => biproduct.hom_ext' _ _ (by simpa), fun h i => by simpa using biproduct.ι _ i ≫= h⟩
  refine ⟨fun h => ⟨h.epi, z.1 h.kills, ?_⟩, fun ⟨e, h⟩ => ⟨e, z.2 h.zero, fun w => h.2.desc' _ (z.1 w)⟩⟩
  obtain ⟨f, e⟩ := h.desc (z.2 (cokernel.condition _))
  rw [ShortComplex.exact_iff_kernel_ι_comp_cokernel_π_zero]; simp [← e]

variable [IsNoetherianRing (P.extend k⟦X⟧).A]

variable (M I) in
theorem exists_quot [(P.extend k⟦X⟧).Homog I] : ∃ (N : _) (q : M ⟶ N), ∀ b, IsQuot I q b := by
  obtain ⟨n, s, hs⟩ := exists_forms (IsNoetherian.noetherian I)
  let f (i) : M.twist (-(s i).deg) ⟶ M := ⟨fun b => act M _ b (s i).val, fun _ _ z => act_central' M (by simp) z _⟩
  refine ⟨_, cokernel.π (biproduct.desc f), fun b => ?_⟩
  have z {W} {f : M.obj b ⟶ W} := kills_iff (f := f) (d := fun i => b + -(s i).deg) hs (by simp)
  refine ⟨inferInstance, z.2 fun i => GrMod.congr_app (f := f i ≫ _) (g := 0) ?_ b, fun {_ u} w => ?_⟩
  · simpa only [biproduct.ι_desc_assoc, comp_zero] using biproduct.ι _ i ≫= cokernel.condition (biproduct.desc f)
  · refine (Exact.map ⟨_, ShortComplex.exact_cokernel (biproduct.desc f)⟩ (GrMod.eval _ _ b)).2.desc' u ?_
    simp [biproduct.desc_eq, Preadditive.sum_comp, f, z.1 w]

omit [IsNoetherianRing (P.extend k⟦X⟧).A]

theorem IsQuot.exists_hom {q : M ⟶ N} (h : ∀ b, IsQuot I q b) {Q : GrMod 𝒜.deg C} (f : M ⟶ Q) (z : ∀ b, Kills I (f.app b)) : ∃ f', q ≫ f' = f := by
  choose u e using fun b => (h b).desc (z b)
  exact ⟨⟨u, fun a b x => (h a).epi.1 _ _ (by rw [← q.comm_assoc, e, reassoc_of% e, f.comm])⟩, GrMod.hom_ext e⟩

theorem Kills.precomp [Lin N] {u : N.obj b ⟶ W} (h : Kills I u) (f : M ⟶ N) : Kills I (f.app b ≫ u) :=
  fun y m a => by rw [act_comm_assoc, h y m, comp_zero]

theorem Kills.of_epi [Lin N] {u : N.obj b ⟶ W} {f : M ⟶ N} [Epi f] (h : Kills I (f.app b ≫ u)) : Kills I u :=
  fun y m a => by rw [← cancel_epi (f.app a), ← act_comm_assoc, h y m, comp_zero]

theorem Kills.mono {J} {u : M.obj b ⟶ W} (h : Kills J u) (l : I ≤ J) : Kills I u := fun y m => h y (l m)

end RamanujanBound.Lift
