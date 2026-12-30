import Gln.GaussianModel.Ramanujan.Sheaf.LinearFormulas
import Gln.GaussianModel.Ramanujan.LengthCategory.Homology

noncomputable section

namespace RamanujanBound.Theta

open CategoryTheory Limits Variety GrMod

attribute [local instance] Abelian.hasFiniteBiproducts

variable {k : Type} [CommRing k] {Y : Variety k} {D : Type} [SmallCategory D] [Abelian D] {ι κ : Type} [Fintype ι] [Fintype κ]

theorem lift_eq_zero {W : D} {P : ι → D} {π : ∀ i, W ⟶ P i} {w} (h : (FreydMitchellEmbedding D).map (biproduct.lift π) w = 0) (i) : (FreydMitchellEmbedding D).map (π i) w = 0 := by
  rw [← biproduct.lift_π π i, Functor.map_comp, ModuleCat.comp_apply, h, map_zero]

section
variable [SemiLength D] {W W' V V' : D} {P : ι → D}

theorem len_le_sum (π : ∀ i, W ⟶ P i) (h : ∀ w, (∀ i, (FreydMitchellEmbedding D).map (π i) w = 0) → w = 0) : len W ≤ ∑ i, len (P i) := by
  have := (mono_iff_elements (FreydMitchellEmbedding D) (biproduct.lift π)).2 ((injective_iff_map_eq_zero _).2 fun w e => h w (lift_eq_zero e))
  exact (len_le_of_mono (biproduct.lift π)).trans_eq (len_biproduct P)

theorem len_kernel_le_sum (u : W ⟶ W') (π : ∀ i, W ⟶ P i) (h : ∀ w, (FreydMitchellEmbedding D).map u w = 0 → (∀ i, (FreydMitchellEmbedding D).map (π i) w = 0) → w = 0) :
    len (kernel u) ≤ ∑ i, len (P i) :=
  len_le_sum (fun i => kernel.ι u ≫ π i) fun w e => (injective_iff_map_eq_zero _).1 ((mono_iff_elements (FreydMitchellEmbedding D) (kernel.ι u)).1 inferInstance) _ <|
    h _ (by rw [← ModuleCat.comp_apply, ← Functor.map_comp, kernel.condition]; simp) (by simpa using e)

theorem len_cokernel_le_sum (u : W ⟶ W') (π : ∀ i, W' ⟶ P i) (h : ∀ w', (∀ i, (FreydMitchellEmbedding D).map (π i) w' = 0) → ∃ w, (FreydMitchellEmbedding D).map u w = w') :
    len (cokernel u) ≤ ∑ i, len (P i) := by
  have z := (FreydMitchellEmbedding D).map_eq_zero_iff.1 ((ker_le_range_iff (FreydMitchellEmbedding D) u (biproduct.lift π)).1 fun w e => h w (lift_eq_zero e))
  have := len_le_of_mono (kernel.lift _ _ z)
  linarith [len_kernel (biproduct.lift π), len_kernel (cokernel.π u), rank_of_epi (cokernel.π u), rank_le_tgt (biproduct.lift π), len_biproduct P]

theorem isoError_kernel_le (d : W ⟶ V) (d' : W' ⟶ V') (u : W ⟶ W') (v : V ⟶ V') (h : d ≫ v = u ≫ d') (w : kernel d ⟶ kernel d')
    (e : w ≫ kernel.ι d' = kernel.ι d ≫ u) : isoError w ≤ isoError u + isoError v := by
  have a := rank_sylvester d v
  have b := rank_sylvester (kernel.ι d) u
  rw [h] at a; rw [← e] at b
  simp only [isoError_eq]
  linarith [len_kernel d, len_kernel d', rank_comp_le_right u d', rank_comp_le_left w (kernel.ι d'), rank_of_mono (kernel.ι d), rank_le_tgt v]

theorem isoError_pow (u : W ⟶ W') : isoError (biproduct.map fun _ : ι => u) = Fintype.card ι * isoError u := by
  simp [isoError_eq, len_biproduct, rank_biproduct_map]; ring

end

variable (Y ι κ) in
structure System where
  (d e : Y.G)
  r : ι → κ → Y.A
  mem (i j) : r i j ∈ Y.deg (e - d)

namespace System

variable (S : System Y ι κ) (M : Y.Sheaf D) {N P : Y.Sheaf D} {W : D} {b : Y.G}

theorem mem' (b i j) : S.r i j ∈ Y.deg (b + S.e - (b + S.d)) := by simpa using S.mem i j

abbrev matrix (b : Y.G) := biproduct.matrix fun i j => M.act (b + S.d) (b + S.e) (S.r i j)

def obj (b : Y.G) : D := kernel (S.matrix M b)

def π (b : Y.G) (i : ι) : S.obj M b ⟶ M.obj (b + S.d) := kernel.ι (S.matrix M b) ≫ biproduct.π _ i

variable {S M} in
theorem hom_ext {u v : W ⟶ S.obj M b} (h : ∀ i, u ≫ S.π M b i = v ≫ S.π M b i) : u = v :=
  (cancel_mono (kernel.ι (S.matrix M b))).1 (biproduct.hom_ext _ _ fun i => (Category.assoc ..).trans ((h i).trans (Category.assoc ..).symm))

theorem comp_matrix (u : W ⟶ _) (j) : (u ≫ S.matrix M b) ≫ biproduct.π _ j = ∑ i, (u ≫ biproduct.π _ i) ≫ M.act _ (b + S.e) (S.r i j) := by
  simp [biproduct.desc_eq, Preadditive.comp_sum]

theorem sum_π (b j) : ∑ i, S.π M b i ≫ M.act _ (b + S.e) (S.r i j) = 0 :=
  (S.comp_matrix M (kernel.ι (S.matrix M b)) j).symm.trans (by rw [kernel.condition]; exact zero_comp)

def lift (u : ι → (W ⟶ M.obj (b + S.d))) (h : ∀ j, ∑ i, u i ≫ M.act _ (b + S.e) (S.r i j) = 0) : W ⟶ S.obj M b :=
  kernel.lift _ (biproduct.lift u) (biproduct.hom_ext _ _ fun j => by rw [comp_matrix]; simpa using h j)

@[reassoc (attr := simp)] theorem lift_π (u : ι → (W ⟶ M.obj (b + S.d))) (h i) : S.lift M u h ≫ S.π M b i = u i :=
  (kernel.lift_ι_assoc ..).trans (biproduct.lift_π ..)

abbrev sheaf : Y.Sheaf D where
  obj := S.obj M
  act a b := .mk' (fun x => S.lift M (fun i => S.π M a i ≫ M.act _ _ x) fun j => by
    have := S.sum_π M a j =≫ M.act _ (b + S.e) x
    simpa [Preadditive.sum_comp, M.act_comp (S.mem' ..), M.act_comp' (S.mem' ..), mul_comm] using this) fun _ _ => hom_ext (by simp)
  act_of_ne {g a b x} h n := hom_ext (by simp [M.act_of_ne (a := a + S.d) (b := b + S.d) h (by simpa [← add_assoc])])
  act_one _ := hom_ext (by simp)
  act_mul {g a b x} c y h e := hom_ext (by simp [M.act_mul (a := a + S.d) (b := b + S.d) _ y h (by simpa [← add_assoc])])

@[reassoc] theorem act_π (a b x i) : (S.sheaf M).act a b x ≫ S.π M b i = S.π M a i ≫ M.act _ _ x := by simp

variable {M}

def map (u : M ⟶ N) : S.sheaf M ⟶ S.sheaf N where
  app b := S.lift N (fun i => S.π M b i ≫ u.app _) fun j => by simpa [Preadditive.sum_comp] using S.sum_π M b j =≫ u.app _
  comm _ _ _ := hom_ext (by simp)

@[reassoc (attr := simp)] theorem map_π (u : M ⟶ N) (b i) : (S.map u).app b ≫ S.π N b i = S.π M b i ≫ u.app _ := by simp [map]

@[simp] theorem map_id : S.map (𝟙 M) = 𝟙 _ := GrMod.hom_ext fun _ => hom_ext (by simp)

@[simp] theorem map_comp (u : M ⟶ N) (v : N ⟶ P) : S.map (u ≫ v) = S.map u ≫ S.map v := GrMod.hom_ext fun _ => hom_ext (by simp)

@[simp] protected theorem map_add (u v : M ⟶ N) : S.map (u + v) = S.map u + S.map v := GrMod.hom_ext fun _ => hom_ext (by simp)

@[simp] protected theorem map_smul {K : Type} [Field K] [Linear K D] (c : K) (u : M ⟶ N) : S.map (c • u) = c • S.map u :=
  GrMod.hom_ext fun _ => hom_ext (by simp)

variable (M)

def val (i : ι) : (S.sheaf M).el →ₗ[Y.A] M.el :=
  (S.sheaf M).descLin (FreydMitchellEmbedding D) (fun b => (M.of (FreydMitchellEmbedding D) _).comp ((FreydMitchellEmbedding D).map (S.π M b i)).hom.toAddMonoidHom) fun a b x h m => by
    have := congr((FreydMitchellEmbedding D).map $(S.act_π M a b x i) m)
    simp only [Functor.map_comp, ModuleCat.comp_apply] at this
    exact (congrArg _ this).trans (M.of_act _ (by simpa) _)

theorem val_of (i w) : S.val M i ((S.sheaf M).of (FreydMitchellEmbedding D) b w) = M.of (FreydMitchellEmbedding D) _ ((FreydMitchellEmbedding D).map (S.π M b i) w) := descLin_of ..

variable {M}

theorem val_mem {m} (h : m ∈ (S.sheaf M).el.deg b) (i) : S.val M i m ∈ M.el.deg (b + S.d) := by
  obtain ⟨w, rfl⟩ := (mem_deg ..).1 h
  exact (mem_deg ..).2 ⟨_, (S.val_of M i w).symm⟩

theorem val_op (r i m) : S.val M i ((S.sheaf M).op (FreydMitchellEmbedding D) r m) = M.op (FreydMitchellEmbedding D) r (S.val M i m) := by
  induction m using mod_induction with
  | add _ _ a b => simp only [map_add, a, b]
  | of b w => rw [op_of, val_of, val_of, op_of, map_smul]

theorem val_map (u : M ⟶ N) (i m) : S.val N i ((S.map u).el m) = u.el (S.val M i m) := by
  induction m using mod_induction with
  | add _ _ a b => simp only [map_add, a, b]
  | of b w =>
    rw [modMap_of, val_of, val_of, modMap_of, ← ModuleCat.comp_apply, ← Functor.map_comp, map_π, Functor.map_comp, ModuleCat.comp_apply]

theorem val_sum (m j) : ∑ i, S.r i j • S.val M i m = 0 := by
  induction m using mod_induction with
  | add _ _ a b => simp only [map_add, smul_add, Finset.sum_add_distrib, a, b, add_zero]
  | of b w =>
    simp only [fun i => S.val_of M i w, ← M.of_act _ (S.mem' ..), ← map_sum, of_eq_zero]
    simpa using congr((FreydMitchellEmbedding D).map $(S.sum_π M b j) w)

theorem val_ext {m n} (h : ∀ i, S.val M i m = S.val M i n) : m = n := by
  refine part_ext _ _ fun b => (mono_iff_elements (FreydMitchellEmbedding D) (kernel.ι (S.matrix M b))).1 inferInstance <| (sumEquiv (FreydMitchellEmbedding D) _).injective <| funext fun i => ?_
  have e (m) := (S.sheaf M).el.proj_comm M.el (S.val M i) (add_left_injective S.d) (fun _ _ h => S.val_mem h i) b m
  have := (e m).symm.trans (h i ▸ e n)
  rw [← of_part, ← of_part, val_of, val_of, of_inj] at this
  exact (congr($((FreydMitchellEmbedding D).map_comp ..) _).symm.trans this).trans congr($((FreydMitchellEmbedding D).map_comp ..) _)

theorem exists_val {m : ι → M.el} (h : ∀ i, m i ∈ M.el.deg (b + S.d)) (z : ∀ j, ∑ i, S.r i j • m i = 0) :
    ∃ n ∈ (S.sheaf M).el.deg b, ∀ i, S.val M i n = m i := by
  choose w e using fun i => (mem_deg ..).1 (h i)
  obtain ⟨w, rfl⟩ := (sumEquiv (FreydMitchellEmbedding D) _).surjective w
  obtain ⟨v, rfl⟩ := (exact_map_elements (FreydMitchellEmbedding D) (ShortComplex.exact_kernel (S.matrix M b)) w).1 <|
    (sumEquiv (FreydMitchellEmbedding D) _).map_eq_zero_iff.1 <| funext fun j => (sumEquiv_matrix ..).trans <| (M.of_eq_zero (FreydMitchellEmbedding D)).1 <| by
      simpa only [map_sum, M.of_act _ (S.mem' ..), e] using z j
  exact ⟨_, (S.sheaf M).of_mem (FreydMitchellEmbedding D) (a := b) v, fun i => (S.val_of M i v).trans (.trans (congrArg _ congr($((FreydMitchellEmbedding D).map_comp ..) v)) (e i))⟩

theorem injective_map {u : M ⟶ N} (h : Function.Injective u.el.hom) : Function.Injective (S.map u).el.hom :=
  fun _ _ e => S.val_ext fun i => h (by rw [← val_map, ← val_map, e])

theorem exact_map {u : M ⟶ N} {v : N ⟶ P} (h : Function.Injective u.el.hom) (e : Function.Exact u.el.hom v.el.hom) :
    Function.Exact (S.map u).el.hom (S.map v).el.hom := by
  refine fun n => ⟨fun z => ?_, by rintro ⟨m, rfl⟩; exact S.val_ext fun i => by rw [val_map, val_map, e.apply_apply_eq_zero, map_zero]⟩
  rw [← (S.sheaf N).el.sum_proj n]
  refine (S.map u).el.hom.range.sum_mem fun b _ => ?_
  choose m hm E using fun i => Mod.exists_preimage u.el (S.val_mem ((S.sheaf N).el.proj_mem b n) i)
    ((e _).1 (by rw [← val_map, ← Mod.proj_hom, z, map_zero, map_zero]))
  obtain ⟨w, -, W⟩ := S.exists_val hm fun j => h (by simp only [map_sum, map_smul, E, val_sum, map_zero])
  exact ⟨w, S.val_ext fun i => by rw [val_map, W, E]⟩

variable [SemiLength D]

theorem len_le (M : Y.Sheaf D) (b) : len (S.obj M b) ≤ Fintype.card ι * len (M.obj (b + S.d)) :=
  (len_le_of_mono (kernel.ι (S.matrix M b))).trans (by simp [len_biproduct])

theorem isoError_le (u : M ⟶ N) (b) :
    isoError ((S.map u).app b) ≤ Fintype.card ι * isoError (u.app (b + S.d)) + Fintype.card κ * isoError (u.app (b + S.e)) := by
  rw [← isoError_pow, ← isoError_pow]
  refine isoError_kernel_le (S.matrix M b) (S.matrix N b) _ _ (by ext; simp) _ (biproduct.hom_ext _ _ fun i => ?_)
  exact (Category.assoc ..).trans <| (S.map_π u b i).trans <| (Category.assoc ..).trans <| by rw [Category.assoc, biproduct.map_π]; rfl

end System

end RamanujanBound.Theta
