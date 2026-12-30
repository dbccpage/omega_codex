import Gln.GaussianModel.Ramanujan.Sheaf.FormalSections
import Gln.GaussianModel.Ramanujan.Variety.Smooth.FlatOn

noncomputable section

namespace RamanujanBound.Average.Corner

open CategoryTheory Limits Variety GrMod Function TensorProduct Filter

variable {k k' : Type} [Field k] [Field k'] {X : Variety k} {Y : Variety k'} {C : Type} [SmallCategory C] [Abelian C] {R : Type} [Ring R]
  (U : C ⥤ ModuleCat.{0} R) [U.Additive] (f : Variety.Map Y X)

abbrev res (M : Y.Sheaf C) : X.Sheaf C := M.restrict f.deg f.ring fun _ _ => f.map_mem

section
variable (M : Y.Sheaf C) {N : Y.Sheaf C}

def incl : (res f M).mod U →ₛₗ[f.ring] M.mod U :=
  Mod.linearOf _ _ ((res f M).desc U fun g => M.of U (f.deg g)) fun g h a ha m hm => by
    obtain ⟨m, rfl⟩ := (mem_deg ..).1 hm
    rw [smul_of _ _ ha rfl, desc_of, desc_of, restrict_act _ _ _ _ (by simpa)]
    exact (M.smul_of U (f.map_mem ha) (map_add ..).symm m).symm

theorem incl_of (g m) : incl U f M ((res f M).of U g m) = M.of U (f.deg g) m := desc_of ..

theorem bijOn_incl (g) : Set.BijOn (incl U f M) (((res f M).mod U).deg g) ((M.mod U).deg (f.deg g)) := by
  refine ⟨fun m hm => ?_, fun m hm m' hm' e => ?_, fun m hm => ?_⟩ <;> obtain ⟨m, rfl⟩ := (mem_deg ..).1 hm
  · rw [incl_of]; exact of_mem ..
  · obtain ⟨m', rfl⟩ := (mem_deg ..).1 hm'
    rw [incl_of, incl_of] at e; exact congrArg _ (M.of_injective U _ e)
  · exact ⟨_, (res f M).of_mem U (a := g) m, incl_of ..⟩

theorem injective_incl (h : Injective f.deg) : Injective (incl U f M) := (injective_iff_map_eq_zero _).2 fun m z =>
  Mod.mem_of_proj_mem _ (S := ⊥) fun g => (bijOn_incl U f M g).injOn (Mod.proj_mem ..) (zero_mem _) <| by
    rw [← Mod.proj_comm _ _ (incl U f M) h fun g _ m => (bijOn_incl U f M g).mapsTo m, z, map_zero, map_zero]

theorem surjective_incl (h : Surjective f.deg) : Surjective (incl U f M) := Mod.induction _
  (h.forall.2 fun g _ m => ((bijOn_incl U f M g).surjOn m).imp fun _ => And.right) fun _ _ ⟨a, e⟩ ⟨b, e'⟩ => ⟨a + b, by rw [map_add, e, e']⟩

variable {M}

theorem incl_map (u : M ⟶ N) (m) : incl U f N (modMap U ((restrictF C f.deg f.ring fun _ _ => f.map_mem).map u) m) = modMap U u (incl U f M m) := by
  induction m using mod_induction with
  | add _ _ a b => simp only [map_add, a, b]
  | of g m => rw [modMap_of]; exact (incl_of ..).trans ((modMap_of U u m).symm.trans (congrArg _ (incl_of U f M g m).symm))

variable {U f} in
theorem exists_res {C' R' : Type} [SmallCategory C'] [Abelian C'] [Ring R'] {U' : C' ⥤ ModuleCat.{0} R'} [U'.Additive] {N : Y.Sheaf C'} {d : X.G} {u}
    (h : u ∈ (M.mod U).homDeg (N.mod U') (f.deg d)) (i : Injective f.deg) :
    ∃ v : (res f M).mod U →ₗ[X.A] (res f N).mod U', ∀ m, incl U' f N (v m) = u (incl U f M m) := by
  have (m : (res f M).mod U) : ∃ n, incl U' f N n = u (incl U f M m) := Mod.induction _
    (fun g _ m => ((bijOn_incl U' f N (g + d)).surjOn (map_add f.deg .. ▸ h _ _ ((bijOn_incl U f M g).mapsTo m))).imp fun _ => And.right)
    (fun _ _ ⟨a, e⟩ ⟨b, e'⟩ => ⟨a + b, by simp only [map_add, e, e']⟩) m
  choose v e using this
  exact ⟨⟨⟨v, fun _ _ => injective_incl U' f N i (by simp only [map_add, e])⟩,
    fun _ _ => injective_incl U' f N i (by simp only [map_smulₛₗ, e, RingHom.id_apply])⟩, e⟩

end

def untwist (E : X.Sheaf C) (d : X.G) : mod (E.twist d) U →ₗ[X.A] E.mod U :=
  descLin (E.twist d) U (fun a => E.of U (a + d)) fun _ _ _ h m => E.of_act U (by simpa) m

theorem untwist_of (E : X.Sheaf C) (d a m) : untwist U E d (of (E.twist d) U a m) = E.of U (a + d) m := descLin_of ..

theorem bijective_untwist (E : X.Sheaf C) (d) : Bijective (untwist U E d) := by
  refine ⟨fun m n e => part_ext _ _ fun a => E.of_injective U (a + d) ?_, mod_induction ((add_right_surjective d).forall.2 fun a m => ⟨_, untwist_of U E d a m⟩)
    fun _ _ ⟨a, e⟩ ⟨b, e'⟩ => ⟨a + b, by rw [map_add, e, e']⟩⟩
  have h := Mod.proj_comm _ _ (untwist U E d) (add_left_injective d) fun g m h => by obtain ⟨m, rfl⟩ := (mem_deg ..).1 h; rw [untwist_of]; exact of_mem ..
  rw [← untwist_of, ← untwist_of, of_part, of_part, ← h, ← h, e]

section
variable {M N : X.Mod} {x : X.Point} {J : Ideal X.A} {u : M ⟶ N}

structure Reduces (x : X.Point) (J : Ideal X.A) (u : M ⟶ N) : Prop where
  flat : X.FlatOn {x} M
  surj (n : N) : n ∈ x.near u.hom.range
  ker (m : M) : u m ∈ (J • ⊤ : Submodule X.A N) → m ∈ x.near (J • ⊤)

theorem near_map {S : Submodule X.A M} {T : Submodule X.A N} (v : M →ₗ[X.A] N) (l : S ≤ T.comap v) {m} (h : m ∈ x.near S) : v m ∈ x.near T :=
  Point.mem_near.2 ((Point.mem_near.1 h).imp fun _ h => ⟨h.1, v.map_smul .. ▸ l h.2⟩)

theorem near_cancel {S : Submodule X.A M} {s : X.Form} (o : s.val ∉ x.ideal) {m} (h : s.val • m ∈ x.near S) : m ∈ x.near S :=
  let ⟨t, n, e⟩ := Point.mem_near.1 h; Point.mem_near.2 ⟨t * s, x.isPrime.mul_notMem n o, by rwa [Form.val_mul, mul_smul]⟩

theorem Reduces.of_sum {ι : Type} [Fintype ι] {M' N' : ι → X.Mod} {v : ∀ i, M' i ⟶ N' i} (h : ∀ i, Reduces x J (v i)) {s : X.Form} (n : s.val ∉ x.ideal)
    (o : ∀ i, M →ₗ[X.A] M' i) (t : ∀ i, M' i →ₗ[X.A] M) (o' : ∀ i, N →ₗ[X.A] N' i) (t' : ∀ i, N' i →ₗ[X.A] N) (e : ∀ m, ∑ i, t i (o i m) = s.val • m)
    (e' : ∀ m, ∑ i, t' i (o' i m) = s.val • m) (ho : ∀ i m, v i (o i m) = o' i (u m)) (ht : ∀ i m, u (t i m) = t' i (v i m)) : Reduces x J u where
  flat := (FlatOn.pi fun i => (h i).flat).of_retract (.pi o) (∑ i, t i ∘ₗ .proj i) (a := s.val) (by simpa) (by simpa)
  surj m := near_cancel n (e' m ▸ sum_mem fun i _ => near_map (t' i) (by rintro _ ⟨m, rfl⟩; exact ⟨_, ht i m⟩) ((h i).surj _))
  ker m z := near_cancel n (e m ▸ sum_mem fun i _ => near_map (t i) (Submodule.smul_top_le_comap_smul_top ..)
    ((h i).ker _ (ho i m ▸ Submodule.smul_top_le_comap_smul_top J (o' i) z)))

theorem Reduces.of_iso {E F E' F' : X.Sheaf C} {u : E ⟶ F} {v : E' ⟶ F'} (h : Reduces x J (modMap U v)) (a : E ≅ E') (b : F ≅ F') (e : u ≫ b.hom = a.hom ≫ v) :
    Reduces x J (modMap U u) := by
  have c {E F H : X.Sheaf C} (u : E ⟶ F) (v : F ⟶ H) (m) : modMap U v (modMap U u m) = modMap U (u ≫ v) m := by simp
  refine .of_sum (ι := Unit) (fun _ => h) (s := 1) x.ideal.one_notMem (fun _ => (modMap U a.hom).hom) (fun _ => (modMap U a.inv).hom)
    (fun _ => (modMap U b.hom).hom) (fun _ => (modMap U b.inv).hom) ?_ ?_ ?_ ?_ <;> simp [c, -modMap_comp, e]
  simp [b.eq_comp_inv.2 e, -modMap_comp]

theorem Reduces.isoOn [X.Homog J] {Z : Set X.Point} (h : ∀ x ∈ Z, Reduces x J u) : X.IsoOn Z (Mod.modIdealMap u J).hom := by
  refine isoOn_iff.2 ⟨injOn_iff.2 fun x z => (Submodule.mkQ_surjective _).forall.2 fun m e => ?_,
    surjOn_iff.2 fun x z => (Submodule.mkQ_surjective _).forall.2 fun n => ?_⟩
  · obtain ⟨s, o, m⟩ := Point.mem_near.1 ((h x z).ker m ((Submodule.Quotient.mk_eq_zero _).1 e))
    exact ⟨_, o, (Submodule.Quotient.mk_eq_zero _).2 m⟩
  · obtain ⟨s, o, m, e⟩ := Point.mem_near.1 ((h x z).surj n)
    exact ⟨_, o, Submodule.Quotient.mk m, congrArg (Submodule.mkQ _) e⟩

end

variable [PreservesFiniteLimits U] [PreservesFiniteColimits U] {E F : X.Sheaf C} {Z : Set X.Point}

theorem isoOn_mod {u : E ⟶ F} (h : IsoNear Z u) : X.IsoOn Z (modMap U u).hom := by
  refine isoOn_iff.2 ⟨Mod.injOn_of_deg _ fun x z a m d e => ?_, Mod.surjOn_of_deg _ fun x z a m d => ?_⟩ <;>
    obtain ⟨s, o, i, j⟩ := h a x z <;> obtain ⟨m, rfl⟩ := (mem_deg ..).1 d <;> refine ⟨_, o, ?_⟩ <;> rw [smul_of _ _ s.mem rfl]
  · rw [(kills_ker_iff U (u.app a) _).2 (by rw [(smul_ker_iff u s a).1 i, U.map_zero]) m (by simpa using e), map_zero]
  · obtain ⟨n, e⟩ := (kills_coker_iff U (u.app _) _).2 (by rw [(smul_coker_iff u s a).1 j, U.map_zero]) m
    exact ⟨_, (modMap_of U u n).trans (congrArg _ e)⟩

theorem reduces_jet [X.Projective] {J : Ideal X.A} [X.Homog J] (S : X.SaturatedOn Z (E.sec (X.O.quot J)).el) (flat : X.FlatOn Z (E.mod U)) {x} (z : x ∈ Z) :
    Reduces x J (modMap U (E.jet Z (X.O.toQuot J))) := by
  have a := isoOn_mod U (E.isoNear_toSatOn Z)
  have b := isoOn_iff.1 (isoOn_mod U ((E.tensor (X.O.quot J)).isoNear_toSatOn .univ))
  have t (m) : modMap U (E.toTensor (X.O.toQuot J)) m = E.tensorElements _ U (Submodule.Quotient.mk 1 ⊗ₜ m) := by
    induction m using mod_induction with
    | add _ _ a b => simp only [tmul_add, map_add, a, b]
    | of a m => rw [modMap_of, E.tensorElements_tmul (X.O.quot J) U (g := 0) (v := Submodule.Quotient.mk 1) ⟨1, X.one_mem, rfl⟩ (zero_add a)]; rfl
  let q := (quotTensorEquivQuotSMul (E.mod U) J).symm ≪≫ₗ .ofBijective _ (E.tensorElements_bijective (X.O.quot J) U)
  have e (m) : modMap U (E.jet Z (X.O.toQuot J)) (modMap U (E.toSatOn Z) m) = modMap U (E.tensor _).toSat (q (Submodule.Quotient.mk m)) := by
    have := congr(modMap U $(S.toSatOn_jet (X.O.toQuot J)))
    rw [modMap_comp, modMap_comp] at this
    exact congr($this m).trans (congrArg (modMap U (E.tensor _).toSat) (t m))
  refine ⟨(a.flatOn_iff.1 flat).mono (by simpa), fun n => ?_, fun m h => ?_⟩
  · obtain ⟨s, o, m, h⟩ := (Mod.surjOn_iff _).1 b.2 x trivial n
    obtain ⟨m, rfl⟩ := q.surjective.comp (Submodule.mkQ_surjective _) m
    exact Point.mem_near.2 ⟨s, o, _, (e m).trans h⟩
  obtain ⟨s, o, m', c⟩ := (Mod.surjOn_iff _).1 (isoOn_iff.1 a).2 x z m
  have dead : (J • ⊤ : Submodule X.A ((E.sec (X.O.quot J)).mod U)) ≤ x.near ⊥ := Submodule.smul_le.2 fun j i n _ => by
    obtain ⟨s, o, m, h⟩ := (Mod.surjOn_iff _).1 b.2 x trivial n
    obtain ⟨m, rfl⟩ := q.surjective m
    exact Point.mem_near.2 ⟨s, o, by rw [smul_comm, ← h, ← map_smul, ← map_smul, Module.isTorsionBySet_quotient_ideal_smul _ J (a := ⟨j, i⟩)]; simp⟩
  obtain ⟨r, o', d⟩ := Point.mem_near.1 (dead h)
  obtain ⟨w, o'', d⟩ := (Mod.injOn_iff _).1 b.1 x trivial (r.val • q (Submodule.Quotient.mk m')) (by rw [map_smul, ← e, c, map_smul, smul_comm, d, smul_zero])
  rw [← map_smul, ← map_smul, q.map_eq_zero_iff] at d
  exact near_cancel o (c ▸ near_map _ (Submodule.smul_top_le_comap_smul_top ..)
    (near_cancel o' (Point.mem_near.2 ⟨w, o'', (Submodule.Quotient.mk_eq_zero _).1 d⟩)))

theorem eventually_H {M : X.Mod} {a h : X.G} (H : ∀ g, ∀ᶠ n : ℕ in atTop, ∀ i, (M.H (i + 1)).deg (g + n • a) = ⊥) (hh : X.Ample h) (g : X.G) :
    ∀ᶠ n : ℕ in atTop, ∀ i, (M.H (i + 1)).deg (g + n • h) = ⊥ := by
  obtain ⟨m, pos, gen⟩ := ((eventually_ne_atTop 0).and (hh.eventually_generated (-a))).exists
  obtain ⟨r, S, e⟩ := gen.exists_fin
  refine ((Nat.tendsto_div_const_atTop pos).eventually (eventually_all.2 fun j : Fin m × Fin r => H (g + j.1.1 • h + j.2.1 • S.deg))).mono fun n z i => ?_
  convert Mod.H_eq_bot_of_box (M := M) (g := g + (n % m) • h + (n / m) • a) S (fun j l i => by
    rw [add_right_comm]; exact z (⟨_, n.mod_lt pos.bot_lt⟩, ⟨j, by simpa using l⟩) i) (n / m) i using 2
  conv_lhs => rw [← n.mod_add_div m]
  rw [e]; module

end RamanujanBound.Average.Corner
