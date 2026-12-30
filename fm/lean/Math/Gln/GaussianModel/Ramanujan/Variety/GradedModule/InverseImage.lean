import Gln.GaussianModel.Ramanujan.Variety.GradedModule.TensorProduct

noncomputable section
namespace RamanujanBound.Variety.Map
open CategoryTheory Function TensorProduct Variety.Mod
variable {k k' k'' : Type} [CommRing k] [CommRing k'] [CommRing k''] {X : Variety k} {Y : Variety k'} {W : Variety k''} (f : Map Y X) {ι : Type}

local notation:60 f " ⬝ " x:60 => @DFunLike.coe (no_index _) (no_index _) (no_index _) _ f (no_index x)

section
variable {M N P T : Type} [AddCommGroup M] [Module X.A M] [AddCommGroup N] [Module X.A N] [AddCommGroup P] [Module X.A P]
  [AddCommGroup T] [Module Y.A T]

@[elab_as_elim] theorem Pull.induction {C : f.Pull M → Prop} (of : ∀ m, C (f.toPull M m)) (add : ∀ x y, C x → C y → C (x + y))
    (smul : ∀ (b : Y.A) x, C x → C (b • x)) (x : f.Pull M) : C x := by
  let _ := f.ring.toAlgebra
  refine TensorProduct.inductionOn (R := X.A) (M := Y.A) (N := M) x (fun b m => ?_) add
  rw [tmul_eq_smul_one_tmul]
  exact smul b _ (of m)

theorem span_toPull : Submodule.span Y.A (.range (f.toPull M)) = ⊤ :=
  Submodule.eq_top_iff'.2 (Pull.induction f (fun m => Submodule.subset_span ⟨m, rfl⟩) (fun _ _ => add_mem) fun b _ => Submodule.smul_mem _ b)

@[ext high] theorem Pull.ext {u v : f.Pull M →ₗ[Y.A] T} (e : ∀ m, u (f.toPull M m) = v (f.toPull M m)) : u = v :=
  LinearMap.ext_on_range f.span_toPull e

def descLin (u : M →ₛₗ[f.ring] T) : f.Pull M →ₗ[Y.A] T :=
  letI := f.ring.toAlgebra
  letI := Module.compHom T f.ring
  haveI : IsScalarTower X.A Y.A T := .of_algebraMap_smul fun _ _ => rfl
  LinearMap.liftBaseChange Y.A (⟨u.toAddHom, u.map_smulₛₗ⟩ : M →ₗ[X.A] T)

@[simp] theorem descLin_toPull (u : M →ₛₗ[f.ring] T) (m : M) : f.descLin u (f.toPull M m) = u m := one_smul Y.A (u m)
@[simp] theorem pullLin_id : f.pullLin (.id : M →ₗ[X.A] M) = .id := Pull.ext f fun _ => rfl
@[simp] theorem pullLin_zero : f.pullLin (0 : M →ₗ[X.A] N) = 0 := Pull.ext f (by simp)
theorem pullLin_comp (u : M →ₗ[X.A] N) (v : N →ₗ[X.A] P) : f.pullLin (v ∘ₗ u) = f.pullLin v ∘ₗ f.pullLin u := Pull.ext f fun _ => rfl

theorem pullLin_surjective {u : M →ₗ[X.A] N} (s : Surjective u) : Surjective (f.pullLin u) :=
  letI := f.ring.toAlgebra; LinearMap.lTensor_surjective Y.A s

theorem pullLin_exact {u : M →ₗ[X.A] N} {v : N →ₗ[X.A] P} (e : Exact u v) (s : Surjective v) : Exact (f.pullLin u) (f.pullLin v) :=
  letI := f.ring.toAlgebra; lTensor_exact Y.A e s

theorem pullLin_exact_of_flat (h : f.ring.Flat) {u : M →ₗ[X.A] N} {v : N →ₗ[X.A] P} (e : Exact u v) : Exact (f.pullLin u) (f.pullLin v) :=
  letI := f.ring.toAlgebra; haveI : Module.Flat X.A Y.A := h; Module.Flat.lTensor_exact Y.A e

theorem pullLin_injective (h : f.ring.Flat) {u : M →ₗ[X.A] N} (i : Function.Injective u) : Function.Injective (f.pullLin u) :=
  letI := f.ring.toAlgebra; haveI : Module.Flat X.A Y.A := h; Module.Flat.lTensor_preserves_injective_linearMap (M := Y.A) u i

instance [Module.Finite X.A M] : Module.Finite Y.A (f.Pull M) := letI := f.ring.toAlgebra; inferInstanceAs (Module.Finite Y.A (Y.A ⊗[X.A] M))
instance [Module.Free X.A M] : Module.Free Y.A (f.Pull M) := letI := f.ring.toAlgebra; inferInstanceAs (Module.Free Y.A (Y.A ⊗[X.A] M))
instance [Module.Flat X.A M] : Module.Flat Y.A (f.Pull M) := letI := f.ring.toAlgebra; inferInstanceAs (Module.Flat Y.A (Y.A ⊗[X.A] M))

instance [Module.FinitePresentation X.A M] : Module.FinitePresentation Y.A (f.Pull M) :=
  letI := f.ring.toAlgebra; inferInstanceAs (Module.FinitePresentation Y.A (Y.A ⊗[X.A] M))

theorem range_pullLin (u : M →ₗ[X.A] N) : (f.pullLin u).range = .span Y.A (.range fun m => f.toPull N (u m)) := by
  rw [← Submodule.map_top, ← f.span_toPull, Submodule.map_span, ← Set.range_comp]; rfl

end

variable {M M' : X.Mod} {N : Y.Mod} {g : X.G} {l : Y.G}

theorem toPull_mem {m : M} (hm : m ∈ M.deg g) : f.toPull M m ∈ (f.pull M).deg (f.deg g) :=
  Submodule.subset_span ⟨0, g, 1, Y.one_mem, m, hm, zero_add _, one_smul ..⟩

@[elab_as_elim] theorem pull_induction {C : f.Pull M → Prop} {x : f.Pull M} (hx : x ∈ (f.pull M).deg l)
    (of : ∀ g h, ∀ b ∈ Y.deg g, ∀ m ∈ M.deg h, g + f.deg h = l → C (b • f.toPull M m)) (add : ∀ x y, C x → C y → C (x + y)) : C x := by
  refine Submodule.closure_induction (p := fun x _ => C x) (by simpa using of l 0 0 (zero_mem _) 0 (zero_mem _)) (fun x y _ _ => add x y) ?_ hx
  rintro c _ ⟨g, h, b, hb, m, hm, e, rfl⟩
  simpa using of g h _ (Submodule.smul_mem _ c hb) m hm e

@[simps] def pullDesc (M : X.Mod) (N : Y.Mod) (u : M →ₛₗ[f.ring] N) (h : ∀ g, ∀ m ∈ M.deg g, u m ∈ N.deg (f.deg g)) : f.pull M ⟶ N :=
  ⟨f.descLin u, fun hx => f.pull_induction hx (fun _ _ _ hb m hm e => by simpa using N.smul_mem' hb (h _ m hm) e)
    fun _ _ a b => by simpa using add_mem a b⟩

theorem pull_ext {u v : f.pull M ⟶ N} (e : ∀ m, u (f.toPull M m) = v (f.toPull M m)) : u = v := hom_injective (Pull.ext f e)

abbrev pullFunctor : X.Mod ⥤ Y.Mod where
  obj := f.pull
  map := f.pullMap
  map_id _ := f.pull_ext fun _ => rfl
  map_comp _ _ := f.pull_ext fun _ => rfl

instance : f.pullFunctor.Additive := ⟨f.pull_ext (by simp)⟩

theorem toPull_smul [Algebra k k'] [f.Linear] (c : k) (m : M) : f.toPull M (c • m) = algebraMap k k' c • f.toPull M m := by
  rw [← algebraMap_smul X.A c m, LinearMap.map_smulₛₗ, Linear.commutes, algebraMap_smul]

instance {Y : Variety k} (f : Map Y X) [f.Linear] : f.pullFunctor.Linear k := ⟨fun u c => f.pull_ext fun m => f.toPull_smul c (u m)⟩

abbrev pullCongr (e : M ≅ M') : f.pull M ≅ f.pull M' := f.pullFunctor.mapIso e

variable (M M')

def pullIsoOf (N : Y.Mod) (u : M →ₛₗ[f.ring] N) (h : ∀ g, ∀ m ∈ M.deg g, u m ∈ N.deg (f.deg g))
    (span : ∀ S : Submodule Y.A N, (∀ m, u m ∈ S) → ∀ n, n ∈ S) (inv : ∃ v : N →ₗ[Y.A] f.Pull M, ∀ m, v (u m) = f.toPull M m) : f.pull M ≅ N :=
  isoOfBijective (f.pullDesc M N u h) <| by
    obtain ⟨v, e⟩ := inv
    exact ⟨LinearMap.injective_of_comp_eq_id _ v (Pull.ext f (by simpa)), span (f.descLin u).range fun m => ⟨_, f.descLin_toPull u m⟩⟩

@[simp] theorem pullIsoOf_toPull (N u h span inv) (m : M) : (f.pullIsoOf M N u h span inv).hom.hom ⬝ f.toPull M m = u m := f.descLin_toPull u m

def pullId : (Map.id X).pull M ≅ M :=
  pullIsoOf _ M M (LinearMap.id (R := X.A)) (fun _ _ => id) (fun _ => id) ⟨(Map.id X).toPull M, fun _ => rfl⟩

@[simp] theorem pullId_toPull (m : M) : (pullId M).hom.hom ⬝ (Map.id X).toPull M m = m := pullIsoOf_toPull ..

def pullComp (f' : Map W Y) {c : Map W X} (e : f.comp f' = c := by rfl) : c.pull M ≅ f'.pull (f.pull M) :=
  haveI : RingHomCompTriple f.ring f'.ring c.ring := ⟨congr(($e).ring)⟩
  c.pullIsoOf M _ ((f'.toPull _).comp (f.toPull M))
    (fun _ _ hm => by subst e; exact f'.toPull_mem (f.toPull_mem hm))
    (fun S h => Pull.induction f' (Pull.induction f h (fun _ _ => (S.comap (f'.toPull _)).add_mem) fun b _ => (S.comap (f'.toPull _)).smul_mem b)
      (fun _ _ => add_mem) fun b _ => S.smul_mem b) <| by
    subst e
    let _ := Module.compHom ((f.comp f').Pull M) f'.ring
    let u : M →ₛₗ[f.ring] (f.comp f').Pull M := ⟨((f.comp f').toPull M).toAddHom, ((f.comp f').toPull M).map_smulₛₗ⟩
    exact ⟨f'.descLin ⟨(f.descLin u).toAddHom, (f.descLin u).map_smul⟩, fun m => (f'.descLin_toPull ..).trans (f.descLin_toPull u m)⟩

@[simp] theorem pullComp_toPull (f' : Map W Y) {c : Map W X} (e : f.comp f' = c) (m : M) :
    (f.pullComp M f' e).hom.hom ⬝ c.toPull M m = f'.toPull _ (f.toPull M m) := pullIsoOf_toPull ..

def pullStructureSheafIso : f.pull X.O ≅ Y.O :=
  f.pullIsoOf X.O Y.O f.ring.toSemilinearMap (fun _ _ => f.map_mem) (fun S h b => by simpa using S.smul_mem b (h 1))
    ⟨.toSpanSingleton Y.A _ (f.toPull X.A 1), fun a => by simpa using ((f.toPull X.A).map_smulₛₗ a 1).symm⟩

@[simp] theorem pullStructureSheafIso_toPull (a : X.A) : f.pullStructureSheafIso.hom (f.toPull X.A a) = f.ring a := pullIsoOf_toPull f X.O ..

@[simps!] def pullTwist (g : X.G) : f.pull (M.twist g) ≅ (f.pull M).twist (f.deg g) :=
  isoOf _ _ (.refl _ _) fun _ _ hx => f.pull_induction (M := M.twist g) hx
    (fun _ _ _ hb _ hm e => (f.pull M).smul_mem' hb (f.toPull_mem (M := M) hm) (by rw [← e, map_add, add_assoc])) fun _ _ => add_mem

def pullLine (g : X.G) : f.pull (X.O.twist g) ≅ Y.O.twist (f.deg g) := f.pullTwist X.O g ≪≫ (twistFunctor _).mapIso f.pullStructureSheafIso

def pullFree (d : ι → X.G) : f.pull (X.free d) ≅ Y.free fun i => f.deg (d i) :=
  f.pullIsoOf (X.free d) _ (Finsupp.mapRange.linearMap f.ring.toSemilinearMap)
    (fun _ _ h => mem_free.2 fun i => by simpa using f.map_mem (mem_free.1 h i))
    (fun S h x => Finsupp.induction_linear x (zero_mem _) (fun _ _ => add_mem) fun i b => by simpa using S.smul_mem b (h (.single i 1)))
    ⟨Finsupp.linearCombination Y.A fun i => f.toPull _ (.single i 1), fun x => Finsupp.induction_linear x (by simp)
      (by simp +contextual only [map_add, implies_true]) fun i a => by simpa using ((f.toPull _).map_smulₛₗ a (Finsupp.single i (1 : X.A))).symm⟩

@[simp] theorem pullFree_toPull (d : ι → X.G) (x : ι →₀ X.A) : (f.pullFree d).hom (f.toPull _ x) = x.mapRange f.ring (map_zero _) :=
  pullIsoOf_toPull f (X.free d) ..

def pullQuot (S : Submodule X.A M) [M.Homog S] (T : Submodule Y.A (f.Pull M)) [(f.pull M).Homog T] (e : .span Y.A (f.toPull M '' S) = T) :
    f.pull (M.quot S) ≅ (f.pull M).quot T :=
  f.pullIsoOf (M.quot S) _ (S.mapQ T (f.toPull M) fun m hm => e.le (Submodule.subset_span ⟨m, hm, rfl⟩))
    (by rintro _ _ ⟨m, hm, rfl⟩; exact ⟨_, f.toPull_mem hm, rfl⟩)
    (fun U h => T.mkQ_surjective.forall.2 (Pull.induction f (fun m => h (S.mkQ m)) (fun _ _ => U.add_mem) fun b _ => U.smul_mem b))
    ⟨T.liftQ (f.pullLin S.mkQ) (e.ge.trans (Submodule.span_le.2 (Set.forall_mem_image.2 fun m hm => by
      simp [(Submodule.Quotient.mk_eq_zero S).2 hm]))), by rintro ⟨m⟩; rfl⟩

@[simp] theorem pullQuot_toPull (S : Submodule X.A M) [M.Homog S] (T : Submodule Y.A (f.Pull M)) [(f.pull M).Homog T] (e) (m : M) :
    (f.pullQuot M S T e).hom.hom ⬝ f.toPull (M ⧸ S) (Submodule.Quotient.mk m) = Submodule.Quotient.mk (f.toPull M m) := pullIsoOf_toPull f (M.quot S) ..

theorem span_smul_top (M : Type) [AddCommGroup M] [Module X.A M] (I : Ideal X.A) :
    Submodule.span Y.A (f.toPull M '' (I • ⊤ : Submodule X.A M)) = I.map f.ring • ⊤ := by
  refine le_antisymm (Submodule.span_le.2 (Set.image_subset_iff.2 ?_)) ?_
  · refine (Submodule.smul_le (P := Submodule.comap (f.toPull M) (I.map f.ring • ⊤))).2 fun a ha m _ => ?_
    rw [Submodule.mem_comap, LinearMap.map_smulₛₗ]
    exact Submodule.smul_mem_smul (Ideal.mem_map_of_mem f.ring ha) trivial
  · rw [← f.span_toPull, Ideal.map, Submodule.span_smul_span]
    refine Submodule.span_mono ?_
    rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨m, rfl⟩, rfl⟩
    exact ⟨a • m, Submodule.smul_mem_smul ha trivial, by simp⟩

abbrev pullModIdeal (I : Ideal X.A) [X.Homog I] : f.pull (M.modIdeal I) ≅ (f.pull M).modIdeal (I.map f.ring) :=
  f.pullQuot M _ _ (f.span_smul_top M I)

variable {M M'} in
abbrev pullCoker (u : M ⟶ M') : f.pull (coker u) ≅ coker (f.pullMap u) :=
  f.pullQuot M' _ _ (by rw [pullMap_hom, range_pullLin, LinearMap.coe_range, ← Set.range_comp]; rfl)

def pullTensor : f.pull (M.tensor M') ≅ (f.pull M).tensor (f.pull M') :=
  let e : f.Pull (M ⊗[X.A] M') ≃ₗ[Y.A] f.Pull M ⊗[Y.A] f.Pull M' := letI := f.ring.toAlgebra; AlgebraTensorModule.distribBaseChange X.A Y.A M M'
  isoOf _ _ e fun _ _ hx => f.pull_induction (M := M.tensor M') hx (fun _ h b hb x hx q => by
    rw [map_smul]
    refine Mod.smul_mem' ((f.pull M).tensor (f.pull M')) hb (tensor_induction hx (fun a b m hm n hn q => ?_) fun _ _ a b => ?_) q
    · exact (f.pull M).tmul_mem (f.pull M') (f.toPull_mem hm) (f.toPull_mem hn) (by rw [← q, map_add])
    · simpa only [map_add] using add_mem a b) fun _ _ a b => by simpa only [map_add] using add_mem a b

@[simp] theorem pullTensor_toPull (m : M) (n : M') : (f.pullTensor M M').hom.hom ⬝ f.toPull _ (m ⊗ₜ[X.A] n) = f.toPull M m ⊗ₜ f.toPull M' n := rfl

@[simps] def pullProd : f.pull (M.prod M') ≅ (f.pull M).prod (f.pull M') where
  hom := Mod.pair (f.pullMap (M.fst M')) (f.pullMap (M.snd M'))
  inv := copair (f.pullMap (M.inl M')) (f.pullMap (M.inr M'))
  hom_inv_id := f.pull_ext (by simp [← map_add])
  inv_hom_id := hom_injective (by ext <;> simp)

@[simps] def pullPi [Fintype ι] [DecidableEq ι] (F : ι → X.Mod) : f.pull (pi F) ≅ pi fun i => f.pull (F i) where
  hom := piLift fun i => f.pullMap (piProj F i)
  inv := piDesc fun i => f.pullMap (piIncl F i)
  hom_inv_id := f.pull_ext (by simp [← map_sum, Finset.univ_sum_single])
  inv_hom_id := hom_ext fun x => funext fun j => by
    have (i) (y : f.Pull (F i)) : f.pullLin (.proj j) (f.pullLin (.single X.A (F ·) i) y) = Pi.single (M := fun i => f.Pull (F i)) i y j := by
      rw [← LinearMap.comp_apply, ← pullLin_comp]
      obtain rfl | n := eq_or_ne j i <;> simp [LinearMap.proj_comp_single_same, LinearMap.proj_comp_single_ne, *]
    simp [this]

def pullSum (F : ι → X.Mod) : f.pull (sum F) ≅ sum fun i => f.pull (F i) :=
  f.pullIsoOf (sum F) _ ⟨(DirectSum.map fun i => (f.toPull (F i)).toAddMonoidHom).toAddHom, fun a x => DFinsupp.ext fun i => (f.toPull _).map_smulₛₗ a (x i)⟩
    (fun _ _ h => mem_sum.2 fun i => f.toPull_mem (mem_sum.1 h i))
    (fun S h x => by
      classical
      refine DirectSum.induction_on x S.zero_mem (fun i => ?_) fun _ _ => add_mem
      let T := S.comap (DirectSum.lof Y.A ι (fun i => f.Pull (F i)) i)
      exact Pull.induction f (C := (· ∈ T)) 
        (fun m => Set.mem_of_eq_of_mem (s := S) (DirectSum.map_of (fun i => (f.toPull (F i)).toAddMonoidHom) i m).symm (h _))
        (fun _ _ => add_mem) fun b _ => T.smul_mem b) <| by
    classical
    refine ⟨DirectSum.toModule Y.A ι _ fun i => f.pullLin (sumIncl F i).hom, fun x =>
      DirectSum.induction_on x (by simp only [map_zero]) (fun i m => ?_) (by simp +contextual only [map_add, implies_true])⟩
    exact (congrArg _ (DirectSum.map_of (fun i => (f.toPull (F i)).toAddMonoidHom) i m)).trans (DirectSum.toModule_lof Y.A i _)

end RamanujanBound.Variety.Map
