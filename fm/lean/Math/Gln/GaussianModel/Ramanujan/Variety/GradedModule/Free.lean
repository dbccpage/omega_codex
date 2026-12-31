import Gln.GaussianModel.Ramanujan.Variety.GradedModule.Basic

noncomputable section
namespace RamanujanBound.Variety.Mod
open CategoryTheory Function
variable {k : Type} [CommRing k] {X : Variety k} {M N P : X.Mod} {g : X.G} {ι κ : Type} {d : ι → X.G} {d' : κ → X.G}

theorem mem_free {x : ι →₀ X.A} : x ∈ (X.free d).deg g ↔ ∀ i, x i ∈ X.deg (g + d i) := Submodule.mem_iInf _

theorem single_mem {i : ι} {a : X.A} (h : a ∈ X.deg (g + d i)) : Finsupp.single i a ∈ (X.free d).deg g :=
  mem_free.2 fun j => by obtain rfl | n := eq_or_ne i j <;> simp [*]

theorem single_one_mem (d : ι → X.G) (i : ι) : Finsupp.single i 1 ∈ (X.free d).deg (-d i) := single_mem (by simpa using X.one_mem)

@[simps] def freeDesc (M : X.Mod) (d : ι → X.G) (v : ι → M) (hv : ∀ i, v i ∈ M.deg (-d i)) : X.free d ⟶ M :=
  ⟨Finsupp.linearCombination X.A v, fun h => Submodule.sum_mem _ fun i _ => M.smul_mem' (mem_free.1 h i) (hv i)⟩

theorem free_ext {u v : X.free d ⟶ M} (e : ∀ i, u (.single i 1) = v (.single i 1)) : u = v := hom_injective (by ext i; exact e i)

theorem free_lift (u : X.free d ⟶ N) (p : M ⟶ N) (h : ∀ x, ∃ m, p m = u x) : ∃ v, v ≫ p = u := by
  choose v hv e using fun i => exists_preimage p (u.map_mem (single_one_mem d i)) (h _)
  exact ⟨M.freeDesc d v hv, free_ext (by simpa)⟩

def ofMatrix [Finite κ] (d : ι → X.G) (d' : κ → X.G) (a : Matrix κ ι X.A) (h : ∀ j i, a j i ∈ X.deg (d' j - d i)) : X.free d ⟶ X.free d' :=
  (X.free d').freeDesc d (fun i => Finsupp.equivFunOnFinite.symm (a · i)) fun i => mem_free.2 fun j => X.O.mem_of_eq (h j i)

def toMatrix (u : X.free d ⟶ X.free d') : Matrix κ ι X.A := .of fun j i => u.hom (.single i 1) j

theorem toMatrix_mem (u : X.free d ⟶ X.free d') (j : κ) (i : ι) : toMatrix u j i ∈ X.deg (d' j - d i) :=
  X.O.mem_of_eq (mem_free.1 (u.map_mem (single_one_mem d i)) j)

theorem toMatrix_injective : Function.Injective (toMatrix (d := d) (d' := d')) := fun _ _ e => free_ext fun i => Finsupp.ext fun j => congr($e j i)

@[simp] theorem toMatrix_ofMatrix [Finite κ] (a : Matrix κ ι X.A) (h) : toMatrix (ofMatrix d d' a h) = a := by ext; simp [toMatrix, ofMatrix]

@[simp] theorem ofMatrix_toMatrix [Finite κ] (u : X.free d ⟶ X.free d') : ofMatrix d d' (toMatrix u) (toMatrix_mem u) = u :=
  toMatrix_injective (toMatrix_ofMatrix ..)

theorem apply_eq_sum [Fintype ι] (u : X.free d ⟶ X.free d') (x : ι →₀ X.A) (j : κ) : u.hom x j = ∑ i, toMatrix u j i * x i := by
  conv_lhs => rw [← Finsupp.univ_sum_single x, map_sum, Finsupp.finsetSum_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [← Finsupp.smul_single_one, map_smul, mul_comm]; rfl

@[simp] theorem toMatrix_id [DecidableEq ι] : toMatrix (𝟙 (X.free d)) = 1 := by ext; simp [toMatrix, Finsupp.single_apply, Matrix.one_apply, eq_comm]

theorem toMatrix_comp [Fintype κ] {σ : Type} {e : σ → X.G} (u : X.free d ⟶ X.free d') (v : X.free d' ⟶ X.free e) :
    toMatrix (u ≫ v) = toMatrix v * toMatrix u := Matrix.ext fun j _ => apply_eq_sum v _ j

@[simps!] def freeIsoPi [Finite ι] (d : ι → X.G) : X.free d ≅ pi fun i => X.O.twist (d i) :=
  isoOf _ _ (Finsupp.linearEquivFunOnFinite X.A X.A ι) fun _ _ h => mem_pi.2 (mem_free.1 h)

@[simps!] def freeIsoSum [DecidableEq ι] (d : ι → X.G) : X.free d ≅ sum fun i => X.O.twist (d i) :=
  isoOf _ _ (finsuppLEquivDirectSum X.A X.A ι) fun _ _ h => mem_sum.2 (mem_free.1 h)

@[simps!] def freeTwist (d : ι → X.G) (g : X.G) : (X.free d).twist g ≅ X.free fun i => d i + g :=
  isoOf _ _ (.refl _ _) fun l x h => mem_free.2 fun i => X.O.mem_of_eq ((mem_free (d := d) (g := l + g)).1 h i) (by abel)

@[simps!] def freeCongr (e : ι ≃ κ) (h : ∀ i, d' (e i) = d i) : X.free d ≅ X.free d' :=
  isoOf _ _ (Finsupp.domLCongr e) fun _ _ m => mem_free.2 fun j => by simpa [← h] using mem_free.1 m (e.symm j)

@[simps!] def freeSum (d : ι → X.G) (d' : κ → X.G) : X.free (Sum.elim d d') ≅ (X.free d).prod (X.free d') :=
  isoOf _ _ (Finsupp.sumFinsuppLEquivProdFinsupp X.A) fun _ _ h =>
    ⟨mem_free.2 fun i => mem_free.1 h (.inl i), mem_free.2 fun i => mem_free.1 h (.inr i)⟩

@[simps!] def freeUnique [Unique ι] (d : ι → X.G) : X.free d ≅ X.O.twist (d default) :=
  isoOf _ _ (Finsupp.uniqueLinearEquiv X.A X.A default) fun _ _ h => mem_free.1 h default

theorem exists_free (M : X.Mod) : ∃ (ι : Type) (d : ι → X.G) (u : X.free d ⟶ M), Surjective u.hom :=
  ⟨Σ g, M.deg g, _, M.freeDesc (-·.1) (·.2) fun i => by simp, (surjective_iff _).2 fun g m hm => ⟨.single ⟨g, m, hm⟩ 1, by simp⟩⟩

theorem exists_finite_free (M : X.Mod) [h : Module.Finite X.A M] : ∃ (n : ℕ) (d : Fin n → X.G) (u : X.free d ⟶ M), Surjective u.hom := by
  obtain ⟨n, d, v, hv, e⟩ := M.exists_generators h.fg_top
  exact ⟨n, -d, M.freeDesc _ v (by simpa), LinearMap.range_eq_top.1 ((Finsupp.range_linearCombination _).trans e)⟩

theorem exists_exact_free (u : M ⟶ N) (h : u.hom.ker.FG) : ∃ (n : ℕ) (d : Fin n → X.G) (v : X.free d ⟶ M), Exact v.hom u.hom := by
  obtain ⟨n, d, v, hv, e⟩ := M.exists_generators h
  exact ⟨n, -d, M.freeDesc _ v (by simpa), LinearMap.exact_iff.2 ((Finsupp.range_linearCombination _).trans e).symm⟩

structure Resolution (M : X.Mod) where
  rank : ℕ → ℕ
  twist (n : ℕ) : Fin (rank n) → X.G
  d (n : ℕ) : X.free (twist (n + 1)) ⟶ X.free (twist n)
  ε : X.free (twist 0) ⟶ M
  surjective : Surjective ε.hom
  exact_zero : Exact (d 0).hom ε.hom
  exact (n : ℕ) : Exact (d (n + 1)).hom (d n).hom

instance [IsNoetherianRing X.A] [Module.Finite X.A M] : Nonempty M.Resolution := by
  obtain ⟨n, d, u, s⟩ := M.exists_finite_free
  let T := Σ (N : X.Mod) (n : ℕ) (d : Fin n → X.G), X.free d ⟶ N
  choose r t v e using fun x : T => exists_exact_free x.2.2.2 (IsNoetherian.noetherian _)
  let x (i : ℕ) : T := i.rec ⟨M, n, d, u⟩ fun _ x => ⟨_, r x, t x, v x⟩
  exact ⟨fun i => (x i).2.1, fun i => (x i).2.2.1, fun i => v (x i), u, s, e (x 0), fun i => e (x (i + 1))⟩

end RamanujanBound.Variety.Mod
