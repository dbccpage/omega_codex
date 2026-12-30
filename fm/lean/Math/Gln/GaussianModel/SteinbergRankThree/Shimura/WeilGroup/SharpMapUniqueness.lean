import Gln.GaussianModel.SteinbergRankThree.Shimura.WeilGroup.ThetaCodeGraph
import Gln.GaussianModel.SteinbergRankThree.Shimura.WeilGroup.PrimeNorms
import Mathlib.GroupTheory.CosetCover
import Mathlib.Topology.Algebra.Group.SubmonoidClosure

noncomputable section
namespace SteinbergRankThree.Weil
open GaussianFoundations GaussianFoundations.Integers GaussianFoundations.Places Filter Topology
open GaussianFoundations.Ideles (Place pnorm DegOne primeClass U flow toFlow)
variable {F : Type} [Field F] [NumberField F] {Z : Flow} {A B C : Artin Z F} {z w g : Z} {c d : Ideles.Class F}

theorem exists_hom (A : Artin Z F) : ∃ a : A.group →ₜ* Ideles.Class F, ∀ z, (z.1, a z) ∈ A.rel := by
  choose a h using fun z : A.group => A.mem_group.1 z.2
  refine ⟨⟨.mk' a fun x y => A.unique (h _) (mul_mem (h x) (h y)), continuous_iff_continuousAt.2 fun z => ?_⟩, h⟩
  refine tendsto_iff_ultrafilter .. |>.2 fun 𝒰 l => ?_
  have t := (continuous_subtype_val.tendsto z).mono_left l
  obtain ⟨c, -, k : Tendsto a 𝒰 _⟩ := (Ideles.Facts.isCompact_preimage_pos (isCompact_closedBall (Z.pos z) 1)).ultrafilter_le_nhds' (𝒰.map a) <|
    mem_of_superset (f := 𝒰.1) ((Z.continuous_pos.tendsto _).comp t (Metric.closedBall_mem_nhds _ one_pos)) fun y m => by simpa [← A.pos_eq (h y)] using m
  rwa [A.unique (A.closed.mem_of_tendsto (t.prodMk_nhds k) (.of_forall h)) (h z)] at k

def conjugate (g : Z) (A : Artin Z F) : Artin Z F where
  rel := A.rel.comap ((MulAut.conj g).symm.toMonoidHom.prodMap (.id _))
  closed := A.closed.preimage (f := fun x : Z × _ => (g⁻¹ * x.1 * g, x.2)) (by fun_prop)
  isOpen := A.isOpen.preimage (f := fun x => g⁻¹ * x * g) (by fun_prop)
  pos_eq h := by simpa using A.pos_eq h
  surjective c := (MulAut.conj g).symm.surjective.exists.1 (A.surjective c)
  eq_one h := A.eq_one (by simpa using h)

@[simp] theorem mem_conjugate : (z, c) ∈ (conjugate g A).rel ↔ (g⁻¹ * z * g, c) ∈ A.rel := .rfl

def Like (A B : Artin Z F) : Prop := ∃ k ≠ 0, ∀ z : Z, ∃ c d, (z ^ k, c) ∈ A.rel ∧ (z ^ k, d) ∈ B.rel ∧ c / d ∈ U F 1

theorem like_of_subgroup (T : Subgroup Z) [T.FiniteIndex] (h : ∀ z ∈ T, ∃ c d, (z, c) ∈ A.rel ∧ (z, d) ∈ B.rel ∧ c / d ∈ U F 1) : Like A B :=
  ⟨T.normalCore.index, Subgroup.FiniteIndex.index_ne_zero, fun z => h _ (T.normalCore_le (T.normalCore.pow_index_mem z))⟩

theorem like_of_le (h : ∀ z c, (z, c) ∈ A.rel → (z, c) ∈ B.rel) : Like A B :=
  have := RayClassTheory.finiteIndex A.isOpen_group
  like_of_subgroup A.group fun z m => (A.mem_group.1 m).imp fun c k => ⟨c, k, h z c k, by simp⟩

theorem Like.symm (h : Like A B) : Like B A := h.imp fun _ => .imp_right fun h z => let ⟨c, d, a, b, m⟩ := h z; ⟨d, c, b, a, (U F 1).div_mem_comm_iff.1 m⟩

theorem Like.trans : Like A B → Like B C → Like A C := fun ⟨k, m, h⟩ ⟨l, n, h'⟩ => ⟨k * l, mul_ne_zero m n, fun z => by
  obtain ⟨c, d, a, b, u⟩ := pow_mul' z k l ▸ h (z ^ l)
  obtain ⟨c', d', a', b', u'⟩ := pow_mul z k l ▸ h' (z ^ k)
  exact ⟨c, d', a, b', by simpa [B.unique b a'] using mul_mem u u'⟩⟩

theorem Like.conjugate (h : Like A B) (g) : Like (conjugate g A) (conjugate g B) := h.imp fun _ => .imp_right fun h z => by
  simpa only [← map_pow] using! h ((MulAut.conj g).symm z)

theorem Like.pow_mem (h : Like A B) (a : (z, c) ∈ A.rel) (b : (z, d) ∈ B.rel) : ∃ k ≠ 0, c ^ k / d ^ k ∈ U F 1 := h.imp fun k => .imp_right fun h => by
  obtain ⟨_, _, a', b', m⟩ := h z
  rwa [A.unique a' (A.rel.pow_mem a k), B.unique b' (B.rel.pow_mem b k)] at m

variable {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {N : Cover Θ Z}

theorem sharp_conjugate (s : A.Sharp N) (g) : (conjugate g A).Sharp N where
  prime n := usual_conj (s.prime n) g
  mem := (usual_conj s.mem g).mono fun w h c k a b => (Artin.mem_group _).2 (A.mem_group.1 (h c (g⁻¹ * k * g) a (by simpa [mul_assoc] using b)))

variable [HasCopies L]

theorem mem_of_usual {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] {T : Subgroup Z} (o : IsOpen (T : Set Z))
    (φ : T →ₜ* G) {K : Set G} (c : IsClosed K) (h : ∀ᶠ w in usual N, ∀ m : w ∈ T, φ ⟨w, m⟩ ∈ K) (z) : φ z ∈ K := by
  by_contra n
  obtain ⟨V, v, V', v', sub⟩ := mem_nhds_prod_iff.1 <|
    (c.isOpen_compl.preimage (f := fun x : T × G => φ x.1 * x.2) (by fun_prop)).mem_nhds (x := (z, 1)) (by simpa)
  obtain ⟨k, near, _, ⟨y, m, rfl⟩, mem⟩ := (((mapClusterPt_one_atTop_pow (φ ⟨_, RayClassTheory.real_mem o 1⟩)).frequently v').and_eventually
    (tendsto_natCast_atTop_atTop.eventually (dense_usual h (o.isOpenMap_subtype_val.image_mem_nhds v)))).exists
  have e : Z.real k = Z.real 1 ^ k := by clear near mem; induction k <;> simp [Z.real_add, pow_succ, *]
  rw [e] at mem
  exact sub (Set.mk_mem_prod m near) (by simpa only [← map_pow, ← map_mul] using! mem (y * ⟨_, RayClassTheory.real_mem o 1⟩ ^ k).2)

theorem exists_agree {ι : Type} [Finite ι] {A : ι → Artin Z F} {T : Subgroup Z} (o : IsOpen (T : Set Z)) (b : T ≤ B.group) (a : ∀ i, T ≤ (A i).group) {M}
    (h : ∀ᶠ w in usual N, w ∈ T → ∃ i c d, (w, c) ∈ B.rel ∧ (w, d) ∈ (A i).rel ∧ c / d ∈ U F M) (m : z ∈ T) :
    ∃ i c d, (z, c) ∈ B.rel ∧ (z, d) ∈ (A i).rel ∧ c / d ∈ U F M := by
  have ex (A : Artin Z F) (l : T ≤ A.group) : ∃ a : T →ₜ* Ideles.Class F, ∀ z, (z.1, a z) ∈ A.rel :=
    (exists_hom A).elim fun a h => ⟨a.comp ⟨Subgroup.inclusion l, continuous_inclusion l⟩, fun z => h ⟨z, _⟩⟩
  choose a ha using fun i => ex _ (a i)
  obtain ⟨b, hb⟩ := ex _ b
  let φ (z : T) (i) : (flow F).ker := ⟨toFlow F (b z / a i z), by simp [← B.pos_eq (hb z), ← (A i).pos_eq (ha i z)]⟩
  obtain ⟨i, k⟩ := Set.mem_iUnion.1 <| mem_of_usual (N := N) o ⟨.mk' φ fun x y => by ext; simp [φ, -map_div, mul_div_mul_comm], show Continuous φ by fun_prop⟩
    (K := ⋃ i, {x | (toFlow F).symm (x i) ∈ U F M}) (isClosed_iUnion_of_finite fun i => Ideles.isCompact_U.isClosed.preimage (by fun_prop))
    (h.mono fun w h m => Set.mem_iUnion.2 <| (h m).imp fun i ⟨c, d, x, y, k⟩ => by rwa [B.unique x (hb ⟨w, m⟩), (A i).unique y (ha i ⟨w, m⟩)] at k) ⟨z, m⟩
  exact ⟨i, _, _, hb ⟨z, m⟩, ha i ⟨z, m⟩, k⟩

theorem Like.eq (h : Like A B) (s : A.Sharp N) (t : B.Sharp N) (a : (z, c) ∈ A.rel) (b : (z, d) ∈ B.rel) : c = d := by
  refine div_eq_one.1 (eq_one_of_levels fun M n => ?_)
  obtain ⟨_, _, _, a', b', m⟩ := exists_agree (N := N) (M := M) (A := fun _ : Unit => B) (T := A.group ⊓ B.group) (A.isOpen_group.inter B.isOpen_group) inf_le_left
    (fun _ => inf_le_right) (by
      filter_upwards [s.prime n, t.prime n] with w s t m
      obtain ⟨⟨c, a⟩, d, b⟩ := And.imp A.mem_group.1 B.mem_group.1 m
      obtain ⟨𝔭, x⟩ := s c a
      obtain ⟨𝔮, y⟩ := t d b
      obtain ⟨k, n, h⟩ := h.pow_mem a b
      exact ⟨(), c, d, a, b, by simpa [eq_of_pow_mem n (Ideles.U_le (one_dvd M) x) (Ideles.U_le (one_dvd M) y) h] using div_mem x y⟩)
    ⟨A.mem_group.2 ⟨c, a⟩, B.mem_group.2 ⟨d, b⟩⟩
  rwa [A.unique a a', B.unique b b']

theorem exists_like_of_usual {ι : Type} [Finite ι] {A : ι → Artin Z F} {T : Subgroup Z} (o : IsOpen (T : Set Z)) (b : T ≤ B.group) (a : ∀ i, T ≤ (A i).group)
    (h : ∀ᶠ w in usual N, w ∈ T → ∃ i c d, (w, c) ∈ B.rel ∧ (w, d) ∈ (A i).rel ∧ c / d ∈ U F 1) : ∃ i, Like B (A i) := by
  have := Fintype.ofFinite ι
  have := RayClassTheory.finiteIndex o
  let H i : Subgroup Z :=
    { carrier := {z | ∃ c d, (z, c) ∈ B.rel ∧ (z, d) ∈ (A i).rel ∧ c / d ∈ U F 1}
      one_mem' := ⟨1, 1, one_mem _, one_mem _, by simp⟩
      mul_mem' := fun ⟨c, d, x, y, k⟩ ⟨c', d', x', y', k'⟩ => ⟨c * c', d * d', mul_mem x x', mul_mem y y', mul_div_mul_comm c .. ▸ mul_mem k k'⟩
      inv_mem' := fun ⟨c, d, x, y, k⟩ => ⟨c⁻¹, d⁻¹, inv_mem x, inv_mem y, inv_div' c d ▸ inv_mem k⟩ }
  obtain ⟨i, -, ⟨n⟩⟩ := Subgroup.exists_finiteIndex_of_leftCoset_cover (s := .univ) (g := 1) (H := fun i => (H i).subgroupOf T) <|
    Set.eq_univ_of_forall fun z => (exists_agree o b a h z.2).elim fun i k => Set.mem_iUnion₂.2 ⟨i, by simp, z, k, one_mul _⟩
  have : (H i).FiniteIndex := ⟨by simpa using Subgroup.relIndex_ne_zero_trans (L := ⊤) n (by simpa using this.1)⟩
  exact ⟨i, like_of_subgroup (H i) fun _ => id⟩

theorem like_conjugate_iff (s : A.Sharp N) : Like (conjugate g A) A ↔ g ∈ A.group := by
  refine ⟨fun h => ?_, fun m => (A.mem_group.1 m).elim fun d k => like_of_le fun z c h => by
    simpa [mul_assoc] using mul_mem (mul_mem k (mem_conjugate.1 h)) (inv_mem k)⟩
  have o : IsOpen (((conjugate g A).group ⊓ A.group : Subgroup Z) : Set Z) := (Artin.isOpen_group _).inter A.isOpen_group
  obtain ⟨t, y, m, k⟩ := (dense_usual s.mem (o.mem_nhds (one_mem _))).exists
  obtain ⟨⟨c, a⟩, d, b⟩ := And.imp (Artin.mem_group _).1 A.mem_group.1 (mul_mem m (RayClassTheory.real_mem o t))
  exact k d g b (h.eq (sharp_conjugate s g) s a b ▸ a)

end SteinbergRankThree.Weil
