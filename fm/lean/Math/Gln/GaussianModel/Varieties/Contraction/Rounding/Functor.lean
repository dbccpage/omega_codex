import Gln.GaussianModel.Varieties.Contraction.Rounding.FreeSheaves

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianVarieties.Contract
open CategoryTheory Limits RamanujanBound Finset Round Function
open Jets (rlen kos kos_apply)

structure Coords {Λ M X ι : Type} [Ring Λ] [AddCommGroup M] [Module Λ M] [AddCommGroup X] [Module Λ X] [Fintype ι] (co : ι → X →ₗ[Λ] M) (re : ι → M →ₗ[Λ] X)
    (N : Submodule Λ M) (t : Submodule Λ X) : Prop where
  co_mem (i) : ∀ s ∈ t, co i s ∈ N
  re_mem (i) : ∀ q ∈ N, re i q ∈ t
  sum : ∀ s ∈ t, ∑ i, re i (co i s) = s

namespace Toric
variable {r : ℕ} {R σ ι κ Λ M X : Type} [Ring R] [Algebra ℚ R] {T : Toric r R} {tw : σ → ℚ} [Ring Λ] [BigLength Λ] [AddCommGroup M] [Module Λ M] [AddCommGroup X] [Module Λ X]

theorem _root_.GaussianVarieties.Contract.Coords.rank [Fintype ι] [Fintype κ] {co re co' re'} {N N' : Submodule Λ M} {t t' : Submodule Λ X} (c : Coords (ι := ι) co re N t)
    (c' : Coords (ι := κ) co' re' N' t') {u : Module.End Λ X} (h : ∀ s ∈ t, u s ∈ t') :
    rlen Λ ((Submodule.pi .univ fun _ => N).map (block fun j i => co' j ∘ₗ u ∘ₗ re i)) = rlen Λ (t.map u) := by
  refine .trans (relLength_eq (B := (t.map u).map (.pi co')) (le_antisymm ?_ ?_)) (congrArg _ ((moduleLength_map_le ..).antisymm ((moduleLength_mono ?_).trans (moduleLength_map_le (∑ i, re' i ∘ₗ .proj i) _))))
  · rintro _ ⟨q, m, rfl⟩; exact ⟨_, ⟨∑ i, re i (q i), sum_mem fun i _ => c.re_mem i _ (m i trivial), rfl⟩, by ext; simp⟩
  · rintro _ ⟨_, ⟨s, m, rfl⟩, rfl⟩; exact ⟨(co · s), fun i _ => c.co_mem i s m, by ext; simp [← map_sum, c.sum s m]⟩
  · rintro _ ⟨s, m, rfl⟩; exact ⟨_, ⟨_, ⟨s, m, rfl⟩, rfl⟩, (LinearMap.sum_apply ..).trans (c'.sum _ (h s m))⟩

variable (T) in
structure Coaction where
  n : ℚ → ℕ
  φ (c d) : R →+ Matrix (Fin (n d)) (Fin (n c)) R
  mem {c d x} : x ∈ T.deg (d - c) → ∀ j k, φ c d x j k ∈ T.deg 0
  mul {c d e x y} : x ∈ T.deg (d - c) → φ d e y * φ c d x = φ c e (y * x)

def blow {m n : ℕ} (φ : R →+ Matrix (Fin m) (Fin n) R) {V W : T.Obj} (f : V ⟶ W) : Matrix (Shape (m :: W.shape)) (Shape (n :: V.shape)) R :=
  .of fun j i => φ (entry j.1 i.1 f) j.2 i.2

theorem blow_mul {l m n : ℕ} {φ : R →+ Matrix (Fin m) (Fin n) R} {ψ : R →+ Matrix (Fin l) _ R} {χ : R →+ _} {P Q S : T.graded.Free tw}
    (h : ∀ {x y}, x ∈ T.deg (tw Q.a - tw P.a) → ψ y * φ x = χ (y * x)) (f : P ⟶ Q) (g : Q ⟶ S) {k} (e : f ≫ g = k) : blow ψ g.1 * blow φ f.1 = blow χ k.1 := by
  subst e; ext j i
  refine .trans ?_ (congrArg (χ · j.2 i.2) (entry_comp f.1 g.1 j.1 i.1).symm)
  simp [blow, ← h (f.2 _ _), Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]

namespace Coaction
variable (C D : T.Coaction) (a b : σ)

def obj (P : T.graded.Free fun c : ℚ => c) : T.Obj :=
  ⟨C.n P.a :: P.V.shape, blow (C.φ P.a P.a) (𝟙 P.V), blow_mul (P := P) (Q := P) C.mul (𝟙 P) (𝟙 P) (Category.comp_id (𝟙 P)), fun j i => C.mem (cast_mem (P.V.mem j.1 i.1)) j.2 i.2⟩

def map {P Q : T.graded.Free fun c : ℚ => c} (f : P ⟶ Q) : C.obj P ⟶ C.obj Q := ⟨blow (C.φ P.a Q.a) f.1,
  (blow_mul (P := P) (Q := Q) (C.mul (e := Q.a)) f (𝟙 Q) (Category.comp_id f) :), (blow_mul (P := P) (Q := P) (C.mul (e := Q.a)) (𝟙 P) f (Category.id_comp f) :)⟩

variable (tw) in
def functor : T.graded.Free (fun c : ℚ => c) ⥤ T.graded.Free tw where
  obj P := ⟨C.obj P, a⟩
  map f := ⟨C.map f, fun j i => cast_mem (C.mem (f.2 j.1 i.1) j.2 i.2)⟩
  map_id _ := rfl
  map_comp {P Q S} f g := Subtype.ext (Subtype.ext ((blow_mul (P := P) (Q := Q) (C.mul (e := S.a)) f g rfl).symm :))

instance : (C.functor tw a).Additive := ⟨fun {P Q _ _} => free_ext fun j i => congrFun₂ ((C.φ P.a Q.a).map_add ..) j.2 i.2⟩

variable {C D a b} in
def hom (ψ : ∀ c d, R →+ Matrix (Fin (D.n d)) (Fin (C.n c)) R) (mem : ∀ c, ∀ x ∈ T.deg 0, ∀ j k, ψ c c x j k ∈ T.deg (tw b - tw a))
    (l : ∀ {c d e x y}, x ∈ T.deg (d - c) → D.φ d e y * ψ c d x = ψ c e (y * x)) (r : ∀ {c d e x y}, x ∈ T.deg (d - c) → ψ d e y * C.φ c d x = ψ c e (y * x)) :
    C.functor tw a ⟶ D.functor tw b where
  app P := ⟨⟨blow (ψ P.a P.a) (𝟙 P.V), (blow_mul (P := P) (Q := P) (l (e := P.a)) (𝟙 P) (𝟙 P) (Category.comp_id (𝟙 P)) :),
    (blow_mul (P := P) (Q := P) (r (e := P.a)) (𝟙 P) (𝟙 P) (Category.comp_id (𝟙 P)) :)⟩, fun j i => mem _ _ (P.V.mem j.1 i.1) j.2 i.2⟩
  naturality P Q f := Subtype.ext <| Subtype.ext
    ((blow_mul (P := P) (Q := Q) (r (e := Q.a)) f (𝟙 Q) (Category.comp_id f)).trans (blow_mul (P := P) (Q := P) (l (e := Q.a)) (𝟙 P) f (Category.id_comp f)).symm :)

end Coaction

variable {v : Values} [Module v.R M] [Module v.R X] {F : T.graded.Free tw ⥤ v.C} [F.Additive]

theorem sum_lin (P) (s) : ∑ i, lin (F.map (into P i)) (lin (F.map (out P i)) s) = s := by
  simp only [← lin_comp, ← lin_sum, ← F.map_sum]; rw [sum_out_into P, F.map_id]; rfl

variable (F) in
structure Shows (act : ∀ a b, (T.line tw a ⟶ T.line tw b) →+ Module.End v.R M) (N : σ → Submodule v.R M) where
  map (a) : (F.obj (T.line tw a)).obj →ₗ[v.R] M
  injective (a) : Function.Injective (map a)
  range (a) : (map a).range = N a
  comm {a b} (f s) : map b (lin (F.map f) s) = act a b f (map a s)

namespace Shows
variable {act} {N : σ → Submodule v.R M} (S : Shows F act N) {P Q : T.graded.Free tw}

variable (P) in
def lift (re : Shape P.V.shape → M →ₗ[v.R] X) := ∑ i, re i ∘ₗ S.map _ ∘ₗ lin (F.map (out P i))

theorem lift_mem {co re} {t : Submodule v.R X} (c : Coords co re (N P.a) t) (s) : S.lift P re s ∈ t :=
  (LinearMap.sum_apply ..).symm.subst (motive := (· ∈ t)) (sum_mem fun i _ => c.re_mem i _ ((S.range _).le ⟨_, rfl⟩))

theorem co_lift {co : _ → X →ₗ[v.R] M} {re : _ → M →ₗ[v.R] X} {u} {f : P ⟶ Q} (h : ∀ j i, act _ _ (arrow (f.2 j i)) = co j ∘ₗ u ∘ₗ re i) (j s) :
    co j (u (S.lift P re s)) = S.map _ (lin (F.map (out Q j)) (lin (F.map f) s)) := by
  rw [← lin_comp, comp_out, F.map_sum, lin_sum]; simp only [lift, LinearMap.sum_apply, map_sum]
  exact sum_congr rfl fun i _ => by rw [lin_comp, S.comm, h]; rfl

theorem lift_map {co re co' re'} {t t' : Submodule v.R X} (c : Coords co re (N P.a) t) (c' : Coords co' re' (N Q.a) t') {u} {f : P ⟶ Q}
    (h : ∀ j i, act _ _ (arrow (f.2 j i)) = co' j ∘ₗ u ∘ₗ re i) (m : ∀ s ∈ t, u s ∈ t') (s) : S.lift Q re' (lin (F.map f) s) = u (S.lift P re s) := by
  rw [← c'.sum _ (m _ (S.lift_mem c s))]; simp only [S.co_lift h]; exact LinearMap.sum_apply ..

theorem lift_bij {co re} {t : Submodule v.R X} (c : Coords co re (N P.a) t) (h : ∀ j i, act _ _ (arrow ((𝟙 P : P ⟶ P).2 j i)) = co j ∘ₗ 1 ∘ₗ re i) :
    Function.Injective (S.lift P re) ∧ (S.lift P re).range = t := by
  have k j s : co j (S.lift P re s) = S.map _ (lin (F.map (out P j)) s) := (S.co_lift h j s).trans (by rw [F.map_id]; rfl)
  refine ⟨fun x y e => ?_, le_antisymm (Set.range_subset_iff.2 (S.lift_mem c)) fun s m => ?_⟩
  · rw [← sum_lin P x, ← sum_lin P y]; exact sum_congr rfl fun i _ => congrArg _ (S.injective _ (by rw [← k, ← k, e]))
  choose y e using fun i => (S.range _).ge (c.co_mem i s m)
  refine ⟨∑ i, lin (F.map (into P i)) (y i), .trans (c.sum _ (S.lift_mem c _)).symm (.trans (sum_congr rfl fun j _ => congrArg _ ?_) (c.sum s m))⟩
  have io i : into P i ≫ out P j = arrow ((𝟙 P : P ⟶ P).2 j i) := free_ext fun _ _ => e_e j i
  rw [k, ← c.sum s m]; simp only [map_sum, ← lin_comp, io, S.comm, h, e]; rfl

end Shows

theorem block_koszul (act : ∀ a b, (T.line tw a ⟶ T.line tw b) →+ Module.End Λ M) {a : Finset (Fin (r + 1)) → σ} {x}
    (h : ∀ U, ∀ j ∈ U, act _ _ (Graded.axis (B := T.graded) T.unit j (a (U.erase j)) (a U)) = x j) :
    (block fun U V => act _ _ ((Graded.koszul (B := T.graded) tw T.unit a).entry V U)) = kos x := LinearMap.ext fun s => funext fun U => by
  simp only [block_apply, kos_apply, map_sum, LinearMap.sum_apply]
  rw [sum_comm]
  exact sum_congr rfl fun j m => (Fintype.sum_eq_single (U.erase j) fun V n => by rw [if_neg n.symm, map_zero]; rfl).trans (by rw [if_pos rfl, map_zsmul, h U j m]; rfl)

theorem axis_eq {a b : σ} (h : tw b - tw a = 1) (j) :
    Graded.axis (B := T.graded) (tw := tw) T.unit j a b = arrow (cast_mem (T.x_mem (Pi.single j 1)) (by simp [h, ← NNRat.cast_sum])) :=
  (dif_pos h).trans (free_ext fun _ _ => mul_one _)

def actOf (ρ : R →+* Module.End Λ M) (a b) : (T.line tw a ⟶ T.line tw b) →+ Module.End Λ M :=
  .mk' (fun f => ρ (entry (V := T.unit) (W := T.unit) () () f.1)) fun _ _ => ρ.map_add ..

theorem Intertwines.exact {F : T.graded.Free (fun c : ℚ => c) ⥤ v.C} [F.Additive] {ρ : R →+* Module.End v.R M} {j} (h : Intertwines ρ F j) (inj : ∀ a, Function.Injective (j a)) {n : ℚ}
    (ex : letI C := Submodule.pi .univ fun U : Finset _ => (j (n + #U)).range; letI d := kos fun i => ρ (T.x (Pi.single i 1)); C ⊓ d.ker ≤ C.map d) (V) :
    letI d := (Graded.koszul _ V fun U => n + #U).map (F ⋙ ObjectProperty.ι _); ∀ c, d.act c = 0 → ∃ b, d.act b = c := by
  let d V := ((Graded.koszul _ V fun U => n + #U).map (F ⋙ ObjectProperty.ι _)).act
  have nat {V W} (g : T.graded.deg V W 0) c U : lin (F.map (X := ⟨V, n + #U⟩) (Y := ⟨W, _⟩) ⟨g.1, Graded.cast_mem g.2⟩) (d V c U) =
      d W (fun U => lin (F.map (X := ⟨V, n + #U⟩) (Y := ⟨W, n + #U⟩) ⟨g.1, Graded.cast_mem g.2⟩) (c U)) U := by
    refine (map_sum ..).trans (sum_congr rfl fun S _ => (lin_comp ..).symm.trans ((congrArg (fun f => lin (F.map f) _) ?_).trans (lin_comp ..)))
    refine (Preadditive.sum_comp ..).trans ((sum_congr rfl fun i _ => ?_).trans (Preadditive.comp_sum ..).symm)
    unfold Graded.axis; split_ifs <;> simp only [smul_zero, zero_comp, comp_zero, Preadditive.zsmul_comp, Preadditive.comp_zsmul]
    exact congrArg _ (Subtype.ext (T.graded.central _ g.1))
  have k c : (fun U => j _ (d T.unit c U)) = kos (fun i => ρ (T.x (Pi.single i 1))) fun U => j _ (c U) := by
    rw [← block_koszul (T := T) (tw := fun c : ℚ => c) (actOf ρ) (a := fun U => n + #U) (x := fun i => ρ (T.x (Pi.single i 1))) fun U i m => by
      rw [axis_eq (by simp [← card_erase_add_one m])]; rfl]
    exact funext fun U => (map_sum ..).trans ((sum_congr rfl fun S _ => h (((Graded.koszul (B := T.graded) _ T.unit _).entry S U).2 () ()) _).trans (block_apply ..).symm)
  intro c (z : d V c = 0)
  let c' (i : Shape V.shape) U := lin (F.map (out ⟨V, n + #U⟩ i)) (c U)
  replace z i U : d T.unit (c' i) U = 0 := (nat ⟨row V i, fun _ _ => V.mem _ _⟩ c U).symm.trans (by rw [z]; exact LinearMap.map_zero _)
  choose b m e using fun i => @ex (fun U => j _ (c' i U)) ⟨fun U _ => ⟨c' i U, rfl⟩, (k (c' i)).symm.trans (funext fun U => by rw [z]; exact LinearMap.map_zero _)⟩
  choose y q using fun i U => m i U trivial
  refine ⟨fun U => ∑ i, lin (F.map (into ⟨V, n + #U⟩ i)) (y i U), funext fun U => .trans ?_ (sum_lin (F := F) ⟨V, n + #U⟩ (c U))⟩
  have add (f : Shape V.shape → ∀ U : Finset (Fin (r + 1)), (F.obj ⟨V, n + #U⟩).obj) : d V (fun U => ∑ i, f i U) U = ∑ i, d V (f i) U := (sum_congr rfl fun _ _ => map_sum ..).trans sum_comm
  refine (add fun i U => lin (F.map (into ⟨V, n + #U⟩ i)) (y i U)).trans
    (sum_congr rfl fun i _ => (nat ⟨col V i, fun _ _ => V.mem _ _⟩ (y i) U).symm.trans (congrArg _ (inj _ ?_)))
  exact congrFun ((k (y i)).trans ((congrArg _ (funext (q i))).trans (e i))) U

end Toric
end GaussianVarieties.Contract
