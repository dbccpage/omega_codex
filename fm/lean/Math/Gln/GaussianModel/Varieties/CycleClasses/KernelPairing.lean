import Gln.GaussianModel.Varieties.CycleClasses.NearlyRegularClass

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

noncomputable section

namespace GaussianVarieties.Class
open Filter GaussianCohomology GaussianFoundations.Laurent RamanujanBound RamanujanBound.Variety Function CategoryTheory Family
open Fintype (card)

variable {R : Type} {I : Type*} [OpField R] [Algebra Qbar R] {X Y : Variety Qbar} (P : Pairing Qbar R R R)

section
variable {A B C : X.Rep R} {A' B' C' : Y.Rep R}

def pure (m : A) (n : A') : P.box A A' := (P.exists_boxes A A').choose m n

variable (A A') in
theorem boxes : P.Boxes A A' (P.box A A') (pure P) := (P.exists_boxes A A').choose_spec

instance [Spaced A] [Spaced A'] : Spaced (no_index (P.box A A')) := Boxes.spaced (boxes P A A')

@[irreducible] def boxMap (u : A ⟶ B) (v : A' ⟶ B') : P.box A A' ⟶ P.box B B' := ((boxes P A A').exists_hom (boxes P B B') u v).choose

theorem boxMap_pure (u : A ⟶ B) (v : A' ⟶ B') : ∀ m n, boxMap P u v (pure P m n) = pure P (u m) (v n) := by
  rw [boxMap]; exact ((boxes P A A').exists_hom (boxes P B B') u v).choose_spec

theorem box_ext {G} {u v : P.box A A' ⟶ G} (h : ∀ m n, u (pure P m n) = v (pure P m n)) : u = v :=
  Variety.Rep.hom_ext ((boxes P A A').tensor.ext (f := u.lin) (g := v.lin) h)

theorem boxMap_comp (u : A ⟶ B) (u' : A' ⟶ B') (v : B ⟶ C) (v' : B' ⟶ C') : boxMap P (u ≫ v) (u' ≫ v') = boxMap P u u' ≫ boxMap P v v' :=
  box_ext P fun _ _ => (boxMap_pure ..).trans ((congrArg (boxMap P v v').hom (boxMap_pure ..)).trans (boxMap_pure ..)).symm

variable (A') in
def boxLeft : X.Rep R ⥤ (X.prod Y).Rep R := ⟨(P.box · A'), (boxMap P · (𝟙 _)), fun _ => box_ext P (boxMap_pure P _ _), fun _ _ => boxMap_comp P _ (𝟙 _) _ (𝟙 _)⟩

variable (A) in
def boxRight : Y.Rep R ⥤ (X.prod Y).Rep R := ⟨P.box A, boxMap P (𝟙 _), fun _ => box_ext P (boxMap_pure P _ _), fun _ _ => boxMap_comp P (𝟙 _) _ (𝟙 _) _⟩

instance : (boxLeft (X := X) P A').Additive :=
  ⟨box_ext P fun m n => (boxMap_pure ..).trans (((boxes ..).tensor.add_left ..).trans congr($(boxMap_pure P _ (𝟙 _) m n) + $(boxMap_pure P _ (𝟙 _) m n)).symm)⟩

instance : (boxRight (Y := Y) P A).Additive :=
  ⟨box_ext P fun m n => (boxMap_pure ..).trans (((boxes ..).tensor.add_right ..).trans congr($(boxMap_pure P (𝟙 _) _ m n) + $(boxMap_pure P (𝟙 _) _ m n)).symm)⟩

private theorem seq_of {G₁ G₂ G₃ b₁ b₂ b₃} (h₁ : P.Boxes A A' G₁ b₁) (h₂ : P.Boxes B B' G₂ b₂) (h₃ : P.Boxes C C' G₃ b₃) (u : A ⟶ B) (u' : A' ⟶ B') (v : B ⟶ C) (v' : B' ⟶ C')
    (i : Injective (P.tensorMap₂ u.lin u'.lin)) (e : Exact (P.tensorMap₂ u.lin u'.lin) (P.tensorMap₂ v.lin v'.lin)) (s : Surjective (P.tensorMap₂ v.lin v'.lin)) : Seq G₁ G₂ G₃ := by
  have k {A : X.Rep R} {A' : Y.Rep R} {G b} (h : P.Boxes A A' G b) : ∃ e : P.Tensor A A' ≃ₗ[R] G, ∀ m n, e (P.tmul m n) = b m n :=
    have ⟨g, a⟩ := P.isTensor.lift _ _ h.tensor.toBilinear
    ⟨.ofBijective g (P.isTensor.bijective h.tensor g a), a⟩
  obtain ⟨e₁, k₁⟩ := k h₁; obtain ⟨e₂, k₂⟩ := k h₂; obtain ⟨e₃, k₃⟩ := k h₃
  obtain ⟨f, hf⟩ := h₁.exists_hom h₂ u u'
  obtain ⟨g, hg⟩ := h₂.exists_hom h₃ v v'
  have a : f.lin ∘ₗ e₁.1 = e₂.1 ∘ₗ P.tensorMap₂ u.lin u'.lin := P.hom_ext (by simp [k₁, k₂, hf])
  have b : g.lin ∘ₗ e₂.1 = e₃.1 ∘ₗ P.tensorMap₂ v.lin v'.lin := P.hom_ext (by simp [k₂, k₃, hg])
  exact ⟨f, g, .of_comp_right (show Injective (f.lin ∘ₗ e₁.1) from a ▸ e₂.injective.comp i) e₁.surjective, Exact.of_ladder_linearEquiv_of_exact (g₁₂ := f.lin) (g₂₃ := g.lin) a b e,
    .of_comp (g := e₂) (show Surjective (g.lin ∘ₗ e₂.1) from b ▸ e₃.surjective.comp s)⟩

theorem Seq.boxLeft : Seq A B C → Seq (P.box A A') (P.box B A') (P.box C A') := fun ⟨u, v, i, e, s⟩ =>
  seq_of P (boxes ..) (boxes ..) (boxes ..) u (𝟙 _) v (𝟙 _) (P.tensorMap_injective i injective_id) (P.exact_left _ e) (P.tensorMap_surjective s surjective_id)

theorem Seq.boxRight : Seq A' B' C' → Seq (P.box A A') (P.box A B') (P.box A C') := fun ⟨u, v, i, e, s⟩ =>
  seq_of P (boxes ..) (boxes ..) (boxes ..) (𝟙 _) u (𝟙 _) v (P.tensorMap_injective injective_id i) (P.exact_right _ e) (P.tensorMap_surjective surjective_id s)

end

section
variable {σ : Type} {x : (X.prod X).System σ} {tw tw' : ℕ → ℤ} (L : Jets.Cx x.scale tw) (L' : Jets.Cx x.scale tw') (N : (X.prod X).Rep R)

def gen (i : L.V 1) : N.twist (tw 1 • x.deg) ⟶ syz N L 1 := Rep.piLift (fun j => if j = i then 𝟙 _ else 0) ≫ Rep.toCoker _

structure Generates (T : (X.prod X).Rep R) (g : L.V 1 → (N.twist (tw 1 • x.deg) ⟶ T)) : Prop where
  rel (r m) : ∑ i, L.d 1 r i • g i m = 0
  span {d} : ∀ t ∈ T.deg d, ∃ m : L.V 1 → N.Part (d + tw 1 • x.deg), ∑ i, g i (m i).1 = t
  lift {U : Type} [AddCommGroup U] (f : L.V 1 → N →+ U) : (∀ r m, ∑ i, f i (L.d 1 r i • m) = 0) → ∃ F : T →+ U, ∀ i m, F (g i m) = f i m
  all (t : T) : ∃ m : L.V 1 → N, ∑ i, g i (m i) = t

theorem generates : Generates L N (syz N L 1) (gen L N) := by
  have k (i) (m : N) : gen L N i m = (mulMat N (L.d 1)).range.mkQ (Pi.single i m) :=
    congrArg (Submodule.mkQ _) (funext fun j => show (if j = i then 𝟙 (N.twist _) else 0).hom m = _ by by_cases h : j = i <;> simp [h] <;> rfl)
  have s (m : _ → N) : ∑ i, gen L N i (m i) = (mulMat N (L.d 1)).range.mkQ m := by simp only [k]; exact (map_sum ..).symm.trans (congrArg _ (Finset.univ_sum_single m))
  refine ⟨fun r m => ?_, fun {d} t h => ?_, fun f z => ?_, (Submodule.mkQ_surjective _).forall.2 fun m => ⟨m, s m⟩⟩
  · simp only [← map_smul]
    exact (s _).trans ((Submodule.Quotient.mk_eq_zero _).2 ⟨Pi.single r m, funext fun _ => by simp [mulMat_apply, Pi.single_apply]⟩)
  · obtain ⟨m, e⟩ := Rep.part_surjective (u := Rep.toCoker (step N L 1)) (Submodule.mkQ_surjective _) d ⟨t, h⟩
    exact ⟨fun i => ⟨m.1 i, Mod.mem_pi.1 m.2 i⟩, (s _).trans congr(($e).val)⟩
  · refine ⟨QuotientAddGroup.lift (mulMat N (L.d 1)).range.toAddSubgroup (∑ i, (f i).comp (Pi.evalAddMonoidHom _ i)) ?_, fun i m => ?_⟩
    · rintro _ ⟨m, rfl⟩; simpa [mulMat_apply] using Finset.sum_comm.trans (Finset.sum_eq_zero fun r _ => z r (m r))
    · rw [k]; exact (AddMonoidHom.finsetSum_apply ..).trans (by simp [Pi.single_apply, apply_ite])

variable {L L' P}

private theorem exists_lift {E M : X.Rep R} {CE G T : (X.prod X).Rep R} {e t b} (he : Generates L' (E.pull (X.fst X)) CE e) (B : P.Boxes E M G b) (ht : Generates L' G T t) :
    ∃ Ψ : M → CE →ₗ[(X.prod X).A] T, (∀ n i m, Ψ n (e i ((X.fst X).toPull E m)) = t i (b m n)) ∧ (∀ n n' z, Ψ (n + n') z = Ψ n z + Ψ n' z) ∧
      (∀ r n z, Ψ (M.act r n) z = P.right r • Ψ n z) ∧ (∀ r n z, Ψ n (r • z) = P.left r • Ψ n z) ∧ ∀ y n z, Ψ (y • n) z = (X.snd X).ring y • Ψ n z := by
  have this (n) : ∃ Ψ : CE →ₗ[(X.prod X).A] T, ∀ i m, Ψ (e i ((X.fst X).toPull E m)) = t i (b m n) := by
    let f : E.pull (X.fst X) →ₗ[(X.prod X).A] G := (X.fst X).descLin ⟨⟨(b · n), (B.tensor.add_left · · n)⟩, (B.left · · n)⟩
    obtain ⟨F, h⟩ := he.lift (fun i => ((t i).hom ∘ₗ f).toAddMonoidHom) fun r m => (Finset.sum_congr rfl fun i _ => ((t i).hom ∘ₗ f).map_smul ..).trans (ht.rel r (f m))
    refine ⟨⟨F, fun y z => show F _ = y • F z from ?_⟩, fun i m => (h ..).trans (congrArg (t i).hom ((X.fst X).descLin_toPull ..))⟩
    obtain ⟨m, rfl⟩ := he.all z
    simp only [Finset.smul_sum, map_sum, ← map_smul, h]
    exact Finset.sum_congr rfl fun i _ => ((t i).hom ∘ₗ f).map_smul ..
  choose Ψ hΨ using this
  have ext {f g : CE →ₗ[(X.prod X).A] T} (h : ∀ i m, f (e i ((X.fst X).toPull E m)) = g (e i ((X.fst X).toPull E m))) (z) : f z = g z := by
    obtain ⟨m, rfl⟩ := he.all z
    rw [map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => LinearMap.congr_fun (Map.Pull.ext (X.fst X) (h i) : f ∘ₗ (e i).hom = g ∘ₗ (e i).hom) _
  have add (n n') : ∀ z, Ψ (n + n') z = Ψ n z + Ψ n' z := ext (g := Ψ n + Ψ n') fun i m => by
    rw [LinearMap.add_apply, hΨ, hΨ, hΨ, B.tensor.add_right]; exact map_add ..
  have act (r : R) (n) : ∀ z, Ψ (M.act r n) z = P.right r • Ψ n z := ext (g := T.act (P.right r) ∘ₗ Ψ n) fun i m => by
    rw [LinearMap.comp_apply, hΨ, hΨ]; exact (congrArg _ (B.tensor.smul_right r m n)).trans ((t i).comm ..)
  have act' (r : R) (n) : ∀ z, Ψ n (r • z) = P.left r • Ψ n z := ext (f := Ψ n ∘ₗ CE.act r) (g := T.act (P.left r) ∘ₗ Ψ n) fun i m => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ← (e i).comm]; erw [E.act_toPull, hΨ, hΨ]; exact (congrArg _ (B.tensor.smul_left r m n)).trans ((t i).comm ..)
  have smul (y : X.A) (n) : ∀ z, Ψ (y • n) z = (X.snd X).ring y • Ψ n z := ext (g := (X.snd X).ring y • Ψ n) fun i m => by
    rw [LinearMap.smul_apply, hΨ, hΨ, B.right]; exact map_smul ..
  exact ⟨Ψ, hΨ, add, act, act', smul⟩

private structure Slice (N : (X.prod X).Rep R) (d : X.G) (M : X.Rep R) where
  ι : M →ₗ[R] N
  π : X.G → N →ₗ[R] M
  smul (y : X.A) (m : M) : ι (y • m) = (X.snd X).ring y • ι m
  smul' {y : X.A} {h : X.G} (g : X.G) (z : N) : y ∈ X.deg h → y • π g z = π (h + g) ((X.snd X).ring y • z)
  mem {g : X.G} {m : M} : m ∈ M.deg g → ι m ∈ N.deg ((X.snd X).deg (g + d)) ∧ π (g + d) (ι m) = m
  mem' {g h : X.G} (z : N) : g = h + d → π g z ∈ M.deg h
  eq {g : X.G} {z : N} : z ∈ N.deg ((X.snd X).deg g) → ι (π g z) = z

private theorem slice (N : (X.prod X).Rep R) (d : X.G) : Nonempty (Slice N d ((N.push (X.snd X)).twist d)) := by
  let _ := Variety.Rep.instModuleCarrier ((N.push (X.snd X)).twist d)
  obtain ⟨π, hπ⟩ : ∃ π : ∀ g, N →ₗ[R] (N.push (X.snd X)).Part g, ∀ g z, (X.snd X).fromPush _ (π g z).1 = N.proj ((X.snd X).deg g) z :=
    ⟨fun g => (N.pushPart (X.snd X) g).symm.1 ∘ₗ N.component _, fun g z => congr($((N.pushPart (X.snd X) g).apply_symm_apply (N.component _ z)).val)⟩
  exact ⟨⟨⟨((X.snd X).fromPush N.toMod).toAddHom, fun r => (X.snd X).fromPush_pushMap (N.op r)⟩,
    fun g => ⟨⟨fun z => (π g z).1, fun a b => congr($((π g).map_add a b).val)⟩, fun r z => congr($((π g).map_smul r z).val)⟩, ((X.snd X).fromPush N.toMod).map_smulₛₗ,
    fun g z l => (X.snd X).push_eq (Mod.smul_mem _ l (π g z).2) (π _ _).2 (by dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; rw [LinearMap.map_smulₛₗ, hπ, hπ, map_add, N.proj_add_smul ((X.snd X).map_mem l)]),
    fun h => ⟨(X.snd X).fromPush_mem h, (X.snd X).push_eq (π _ _).2 h ((hπ ..).trans (N.proj_of_mem ((X.snd X).fromPush_mem h)))⟩,
    fun z h => (congrArg (N.push (X.snd X)).deg h).le (π _ z).2, fun h => (hπ ..).trans (N.proj_of_mem h)⟩⟩

private theorem exists_exchange {A M M' : X.Rep R} {CA CE H T U : (X.prod X).Rep R} {d a u c} (ha : Generates L (A.pull (X.fst X)) CA a) (p : Slice CA d M) (q : Slice CE d M')
    (C : P.symm.Boxes A M' H c) (hu : Generates L H U u) (Ψ : M → CE →ₗ[(X.prod X).A] T) (add : ∀ n n' z, Ψ (n + n') z = Ψ n z + Ψ n' z)
    (act : ∀ (r : R) n z, Ψ (r • n) z = P.right r • Ψ n z) (act' : ∀ r n z, Ψ n (r • z) = P.left r • Ψ n z) (smul : ∀ y n z, Ψ (y • n) z = (X.snd X).ring y • Ψ n z) :
    ∃ Φ : U →ₗ[R] T, ∀ i m n, Φ (u i (c m n)) = Ψ (p.π (-(tw 1 • x.deg).2) (a i ((X.fst X).toPull A m))) (q.ι n) := by
  generalize -(tw 1 • x.deg).2 = g
  obtain ⟨k, hk, lin⟩ : ∃ k : L.V 1 → A →ₗ[R] CA, (∀ i m, a i ((X.fst X).toPull A m) = k i m) ∧ ∀ i v m, k i (v • m) = (X.fst X).ring v • k i m :=
    ⟨fun i => ⟨((a i).hom.comp ((X.fst X).toPull A)).toAddHom, fun r m => (congrArg (a i).hom (A.act_toPull _ r m).symm).trans ((a i).comm ..)⟩, fun _ _ => rfl,
      fun i => ((a i).hom.comp ((X.fst X).toPull A)).map_smulₛₗ⟩
  choose Θ hΘ using fun i => C.tensor.lift T (fun m n => Ψ (p.π g (k i m)) (q.ι n))
    ⟨fun _ _ _ => by rw [map_add, map_add, add], fun _ _ _ => by rw [map_add, map_add], fun _ _ _ => by rw [map_smul, map_smul, act]; rfl, fun _ _ _ => by rw [map_smul, act']; rfl⟩
  have key (i m n) {z d} (h : z ∈ (X.prod X).deg d) : Θ i (z • c m n) = Ψ (p.π (d.2 + g) (z • k i m)) (q.ι n) := by
    refine prod_induction h (fun v _ y l => ?_) fun (v w : (X.prod X).A) h k => ?_
    · rw [show v ⊗ₜ y = (X.snd X).ring y * (X.fst X).ring v from ((Algebra.TensorProduct.tmul_mul_tmul 1 v y 1).trans (by rw [one_mul, mul_one])).symm]
      erw [mul_smul, mul_smul]
      rw [← C.left, ← C.right, hΘ, q.smul, map_smul, ← smul, p.smul' _ _ l, lin]
    · erw [add_smul, add_smul]; rw [map_add, map_add, add, h, k]
  obtain ⟨F, hF⟩ := hu.lift (fun i => (Θ i).toAddMonoidHom) fun r z => by
    simpa using C.tensor.ext (f := ∑ i, Θ i ∘ₗ op H (L.d 1 r i)) (g := 0) (fun m n => by
      simp only [LinearMap.sum_apply, LinearMap.comp_apply, op_apply, key _ m n (L.maps 1 r _), ← hk]
      let φ := (AddMonoidHom.mk' (Ψ · (q.ι n)) (add · · _)).comp (p.π (((tw 1 - tw (1 + 1)) • x.deg).2 + g)).toAddMonoidHom
      exact (map_sum φ ..).symm.trans ((congrArg φ (ha.rel ..)).trans φ.map_zero)) z
  refine ⟨⟨F, fun r z => show F _ = r • F z from ?_⟩, fun i m n => hk i m ▸ (hF ..).trans (hΘ ..)⟩
  obtain ⟨m, rfl⟩ := hu.all z
  rw [Finset.smul_sum, map_sum, map_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => (congrArg F ((u i).comm r _).symm).trans ((hF ..).trans (((Θ i).map_smul r _).trans (congrArg _ (hF ..).symm)))

private theorem pull_induction (A : X.Rep R) {g : (X.prod X).G} (U : AddSubgroup (A.pull (X.fst X)))
    (h : ∀ (m : A.deg g.1) (y : X.deg g.2), (X.snd X).ring y • (X.fst X).toPull A m ∈ U) (z : (A.pull (X.fst X)).Part g) : z.1 ∈ U := by
  obtain ⟨v, k⟩ := (((A.isBox X.O).ofIso A.boxStructureSheafIso).part g.1 g.2).surjective ⟨z.1, z.2⟩
  refine Set.mem_of_eq_of_mem congr(($k).1).symm (TensorProduct.inductionOn (motive := fun v => ((((A.isBox X.O).ofIso A.boxStructureSheafIso).part g.1 g.2) v).1 ∈ U) v
    (fun m y => ?_) fun _ _ a b => by rw [map_add]; exact U.add_mem a b)
  erw [IsBox.part_tmul, pullBox_tmul]; exact h m y

private theorem fubini_le {A E M M' : X.Rep R} {CA CE G H T U : (X.prod X).Rep R} {d : X.G} {a e t u b c} [Spaced U] (ha : Generates L (A.pull (X.fst X)) CA a)
    (he : Generates L' (E.pull (X.fst X)) CE e) (p : Slice CA d M) (q : Slice CE d M') (B : P.Boxes E M G b) (C : P.symm.Boxes A M' H c)
    (ht : Generates L' G T t) (hu : Generates L H U u) : dim T 0 ≤ dim U 0 := by
  obtain ⟨Ψ, hΨ, add, act, act', smul⟩ := exists_lift he B ht
  obtain ⟨Φ, hΦ⟩ := exists_exchange ha p q C hu Ψ add act act' smul
  rw [dim, dim, ← realModuleDim_congr (levelPart T 0), ← realModuleDim_congr (levelPart U 0)]
  refine (realModuleDim_mono (B := (level U 0).map Φ) fun z h => ?_).trans (realDim_le_of_surjective _ (Φ.submoduleMap_surjective _))
  obtain ⟨z, rfl⟩ := ht.span z h
  refine Submodule.sum_mem _ fun j _ => ?_
  let V := ((level U 0).map Φ).comap (show G →ₗ[R] T from (t j).lin)
  refine (B.part _ _).induction (p := (·.1 ∈ V)) (z j) (fun m' n => ?_) (fun _ _ => V.add_mem) fun r _ => V.smul_mem r
  obtain ⟨w, k⟩ := ha.span _ (p.mem n.2).1
  change b m'.1 n.1 ∈ V
  rw [← (p.mem n.2).2, ← k]
  let ψ := (AddMonoidHom.mk' (b m'.1) (B.tensor.add_right _)).comp (p.π ((0 + tw' 1 • x.deg).2 + d)).toAddMonoidHom
  refine (V.toAddSubgroup.comap ψ).sum_mem fun i _ => pull_induction A ((V.toAddSubgroup.comap ψ).comap (a i).hom.toAddMonoidHom) (fun m y => ?_) (w i)
  have fix : e j ((X.fst X).toPull E m'.1) ∈ CE.deg ((X.snd X).deg (-(tw' 1 • x.deg).2)) := (e j).mod.map_mem <| (congrArg (E.pull (X.fst X)).deg
    (show (X.snd X).deg (-(tw' 1 • x.deg).2) + tw' 1 • x.deg = (X.fst X).deg (0 + (tw' 1 • x.deg).1) from Prod.ext rfl (neg_add_cancel _))).ge ((X.fst X).toPull_mem m'.2)
  refine ⟨u i (c m.1 (y.1 • q.π (-(tw' 1 • x.deg).2) (e j ((X.fst X).toPull E m'.1)))), (u i).mod.map_mem (C.mem (h := 0 + (tw 1 • x.deg).2) m.2 ?_), ?_⟩
  · rw [q.smul' _ _ y.2]; exact q.mem' _ (show 0 + (tw' 1 • x.deg).2 + d + (tw 1 • x.deg).2 + _ = _ by abel)
  rw [hΦ, q.smul, q.eq fix, map_smul, ← smul, hΨ, p.smul' _ _ y.2]
  exact congrArg₂ (fun g z => t j (b m'.1 (p.π g z))) (add_neg_cancel_right ..) ((a i).hom.map_smul ..).symm

variable (P L) in
def pair (A M : X.Rep R) : ℝ := dim (syz (P.box A M) L 1) 0

theorem pair_comm {S} [Embedded X S] (A E : X.Rep R) [Spaced A] [Spaced E] (d : X.G) :
    pair P L A (((syz (E.pull (X.fst X)) L' 1).push (X.snd X)).twist d) = pair P.symm L' E (((syz (A.pull (X.fst X)) L 1).push (X.snd X)).twist d) :=
  (fubini_le (P := P) (generates ..) (generates ..) (slice _ d).some (slice _ d).some (boxes ..) (boxes ..) (generates ..) (generates ..)).antisymm
    (fubini_le (P := P.symm) (generates ..) (generates ..) (slice _ d).some (slice _ d).some (boxes ..) (boxes P ..) (generates ..) (generates ..))

variable {N}

theorem Seq.abs_dim_syzygy_sub_add_le {A C : (X.prod X).Rep R} [Spaced A] [Spaced N] [Spaced C] (t : Seq A N C) (d) :
    |Class.dim (syz N L 1) d - (Class.dim (syz A L 1) d + Class.dim (syz C L 1) d)| ≤ Class.dim (Rep.ker (toTerm A L 0)) d := by
  obtain ⟨u, v, i, e, s⟩ := t
  have := dim_ker_of_exact (syzygyMap_exact L e s 1) d
  rw [abs_of_nonpos (by linarith [dim_nonneg (Rep.ker (syzygyMap L u 1)) d])]
  refine le_trans (by linarith) (dim_le_of_injective (B := Rep.ker (toTerm A L 0)) (Variety.Rep.lift (Rep.fromKer (syzygyMap L u 1)) ?_) (fun _ _ h => Subtype.ext congr(($h).1)) d)
  rintro ⟨⟨m⟩, z⟩
  exact i.comp_left ((step_termMap L u m).symm.trans ((congrArg (toTerm N L 0).hom z).trans ((map_zero _).trans (termMap L u 0).hom.map_zero.symm)))

theorem pair_le (A M : X.Rep R) [Spaced A] [Spaced M] : |pair P L A M| ≤ card (L.V 1) * (dim A (tw 1 • x.deg.1) * dim M (tw 1 • x.deg.2)) := by
  rw [pair, abs_of_nonneg (dim_nonneg ..), ← Boxes.dim (boxes P A M)]
  exact (dim_le_of_surjective (Rep.toCoker _) (Submodule.mkQ_surjective _) 0).trans_eq ((dim_copies _).trans (by rw [zero_add]; rfl))

theorem pair_pow (A M : X.Rep R) [Spaced A] [Spaced M] (ι : Jets.Idx) : pair P L A (.pi fun _ : ι => M) = card ι * pair P L A M :=
  (dim_congr (Rep.isoOfBijective _ (bijective_pow (boxRight P A ⋙ syzygyFunctor L 1) ι M)) 0).trans ((dim_pi (fun _ : ι => syz (P.box A M) L 1) 0).trans (by simp [pair]))

end

end GaussianVarieties.Class
