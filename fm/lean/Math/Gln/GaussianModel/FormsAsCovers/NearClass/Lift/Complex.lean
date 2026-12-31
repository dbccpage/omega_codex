import Gln.GaussianModel.FormsAsCovers.NearClass.Lift.Defs

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Near.Lift
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large RamanujanBound.Free Grand Grand.GradedComplexes Function Filter Finset
variable {G B 𝕊 A : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike 𝕊 B] [AddSubgroupClass 𝕊 B] {𝒜 : G → 𝕊} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} [Ring A] {𝔽 : Frame A 𝔸} {R : Type} [Ring R]

theorem Frame.eventually_nef (𝔽 : Frame A 𝔸) (g : G) : ∀ᶠ n : ℕ in atTop, g + n • 𝔸.h ∈ 𝔽.nef := by
  obtain ⟨n, h⟩ := 𝔽.absorbs g
  filter_upwards [eventually_ge_atTop n] with k l
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le l
  rw [add_smul, ← add_assoc]; exact add_mem h (nsmul_mem 𝔽.mem k)

variable (𝔽 R) in
structure Filtered where
  M : Type
  [group : AddCommGroup M]
  [module : Module R M]
  act : A →+* Module.End R M
  sec : 𝔽.nef → Submodule R M
  act_mem {g g' : 𝔽.nef} {a x} : a ∈ 𝒜 (g' - g) → x ∈ sec g → act (𝔽.val a) x ∈ sec g'

attribute [instance] Filtered.group Filtered.module

namespace Filtered
variable (E F H : Filtered 𝔽 R)

def full (a : G) : Submodule R E.M := .span R {y | ∃ g : 𝔽.nef, ∃ b ∈ 𝒜 (a - g), ∃ x ∈ E.sec g, E.act (𝔽.val b) x = y}

theorem full_sec (g : 𝔽.nef) : E.full g = E.sec g :=
  le_antisymm (Submodule.span_le.2 fun _ ⟨_, _, b, _, x, e⟩ => e ▸ E.act_mem b x) fun x m =>
    Submodule.subset_span ⟨g, 1, by simpa using SetLike.one_mem_graded 𝒜, x, m, by simp⟩

theorem act_full (a b : G) : ∀ x ∈ 𝒜 (b - a), ∀ m ∈ E.full a, E.act.comp 𝔽.val x • m ∈ E.full b := fun x h =>
  (Submodule.span_le (p := (E.full b).comap (E.act (𝔽.val x)))).2 fun _ ⟨g, c, k, v, m, e⟩ =>
    Submodule.subset_span ⟨g, x * c, by simpa using SetLike.mul_mem_graded h k, v, m, by simp [← e]⟩

abbrev mod : GrMod 𝒜 (ModuleCat.{0} R) := filtMod 𝒜 (E.act.comp 𝔽.val) E.full E.act_full

def ExactAt (g : 𝔽.nef) : Prop := Acyclic 𝔸 (E.act.comp 𝔽.val) fun k => (E.sec (g + k • 𝔽.h) : Set E.M)

theorem good_iff (g : 𝔽.nef) : (∀ n : ℕ, 𝔸.Good E.mod (g + n • 𝔸.h)) ↔ ∀ n : ℕ, E.ExactAt (g + n • 𝔽.h) := by
  obtain ⟨V, F, w, e⟩ : ∃ (V : _) (F : (affine 𝔸).Elements (fun n : ℤ => g.1 + n • 𝔸.h) E.mod V) (w : ℕ → V →+ E.M),
      ∀ (k : ℕ) (n : ℤ) m, w k (F.of n m) = if n = k then m.1 else 0 :=
    ⟨_, rayElements 𝔸 E.mod g (𝟭 _), fun k => GrMod.desc _ _ fun n : ℤ => if n = k then (E.full _).subtype.toAddMonoidHom else 0,
      fun k n m => (GrMod.desc_of ..).trans (by split <;> rfl)⟩
  have mem (n : ℤ) i : (coords 0 r).val i ∈ (Sp 0 r).deg (n + 1 - n : ℤ) := (add_sub_cancel_left n 1).symm ▸ (coords 0 _).mem i
  have smul k i (m : V) : w (k + 1) ((coords 0 r).val i • m) = E.act.comp 𝔽.val (𝔸.x i) • w k m := F.induction (fun (n : ℤ) m => by
    rw [← F.of_act (a := n) (b := (n + 1 : ℤ)) (mem n i), e, e, affine_coords, filtMod_act (by simpa [add_smul] using 𝔸.mem i)]
    simp [apply_ite (E.act _)]) (fun _ _ a b => by simp only [smul_add, map_add, a, b]) m
  have sec (k : ℕ) : E.full (g.1 + (k : ℤ) • 𝔸.h) = E.sec (g + k • 𝔽.h) := by rw [← full_sec]; simp
  have into k (m : V) : w k m ∈ E.sec (g + k • 𝔽.h) := F.induction (fun (n : ℤ) m => by
    rw [e]; split_ifs with h; swap; exact zero_mem _
    subst h; exact (sec k).le m.2) (fun _ _ a b => map_add (w k) .. ▸ add_mem a b) m
  have onto (k : ℕ) x (m : x ∈ E.sec (g + k • 𝔽.h)) : ∃ v ∈ V.deg (k : ℤ), w k v = x := ⟨_, F.of_mem (k : ℤ) ⟨x, (sec k).ge m⟩, (e ..).trans (ite_eq_left rfl)⟩
  have inj (k : ℕ) {u v} (a : u ∈ V.deg (k : ℤ)) (b : v ∈ V.deg (k : ℤ)) (q : w k u = w k v) : u = v := by
    obtain ⟨⟨x, rfl⟩, y, rfl⟩ := And.intro (F.mem_deg.1 a) (F.mem_deg.1 b)
    exact congrArg _ (Subtype.ext (by rwa [e, e, ite_eq_left rfl, ite_eq_left rfl] at q))
  have d (n : ℕ) (c : Finset _ → V) T : w (n + #T) (Koszul.d (coords 0 r).val c T) = kos 𝔸 (E.act.comp 𝔽.val) (fun U => w (n + #U) (c U)) T := by
    simp only [Koszul.d_apply, map_sum, map_zsmul, kos_apply]
    exact sum_congr rfl fun i m => congrArg _ (card_erase_add_one m ▸ smul (n + _) ..)
  have deg (n : ℕ) {c : Finset _ → V} (h : ∀ T, c T ∈ V.deg ((n + #T : ℕ) : ℤ)) T : Koszul.d (coords 0 r).val c T ∈ V.deg ((n + #T : ℕ) : ℤ) :=
    sum_mem fun i m => zsmul_mem (by
      obtain ⟨x, e⟩ := F.mem_deg.1 (h (T.erase i))
      rw [← card_erase_add_one m, ← e]
      exact F.mem_deg.2 ⟨_, F.of_act (b := ((n + #(T.erase i) : ℕ) + 1 : ℤ)) (mem _ i) x⟩) _
  have cast (n : ℕ) (T : Finset (Fin (r + 1))) : V.deg (n + ∑ _ ∈ T, 1 : ℤ) = V.deg ((n + #T : ℕ) : ℤ) := congrArg V.deg (show (_ : ℤ) = _ by simp)
  simp only [good_iff_koszul F, ExactAt, add_assoc, ← add_smul]
  refine forall_congr' fun n => ⟨fun h c m z => ?_, fun h p c m z => ?_⟩
  · choose v m e using fun T => onto _ _ (m T)
    have k p T : (if #T = p then v T else 0) ∈ V.deg ((n + #T : ℕ) : ℤ) := by split; exacts [m T, zero_mem _]
    choose b q using fun p => h p (fun T => if #T = p then v T else 0) ⟨fun T => (cast n T).ge (k p T), fun _ n => ite_eq_right n⟩ <| funext fun T =>
      inj _ (deg n (k p) T) (zero_mem _) <| (d ..).trans <| .trans (by
        by_cases l : p + 1 = #T
        · exact (kos_congr fun U _ => by rw [ite_eq_left (by omega), e]).trans (congrFun z T)
        · exact (kos_congr (c' := 0) fun U _ => by rw [ite_eq_right (by omega)]; exact map_zero _).trans (by simp)) (map_zero _).symm
    refine ⟨fun T => w (n + #T) (b (#T + 1) T), fun _ => into .., funext fun T => ?_⟩
    refine (kos_congr fun U k => by rw [k]).trans ((d n (b #T) T).symm.trans ?_)
    exact (congrArg _ ((congrFun (q #T) T).trans (ite_eq_left rfl))).trans (e T)
  obtain ⟨b, k, q⟩ := h (fun T => w (n + #T) (c T)) (fun _ => into ..) (funext fun T => (d ..).symm.trans ((congrArg _ (congrFun z T)).trans (map_zero _)))
  choose v k e using fun T => onto _ _ (k T)
  exact ⟨v, funext fun T => inj _ (deg n k T) ((cast n T).le (m.mem T)) ((d ..).trans (by simp only [e]; exact congrFun q T))⟩

variable {E} in
theorem good (h : ∀ g, E.ExactAt g) (g : 𝔽.nef) : 𝔸.Good E.mod g := by simpa using (E.good_iff g).2 (fun _ => h _) 0

def maps : AddSubgroup (E.M →ₗ[R] F.M) where
  carrier := {f | (∀ a x, f (E.act a x) = F.act a (f x)) ∧ ∀ g, ∀ x ∈ E.sec g, f x ∈ F.sec g}
  zero_mem' := by simp
  add_mem' f g := ⟨by simp [f.1, g.1], fun p x m => add_mem (f.2 p x m) (g.2 p x m)⟩
  neg_mem' f := ⟨by simp [f.1], fun p x m => neg_mem (f.2 p x m)⟩

variable {E F H}

def map (f : maps E F) : E.mod ⟶ F.mod := GrMod.homMk (fun a => ModuleCat.ofHom (f.1.restrict (p := E.full a) (q := F.full a) <|
    (Submodule.span_le (p := (F.full a).comap f.1)).2 fun _ ⟨g, b, k, x, m, e⟩ => Submodule.subset_span ⟨g, b, k, _, f.2.2 g x m, e ▸ (f.2.1 ..).symm⟩))
  fun a b x hx => ModuleCat.hom_ext <| LinearMap.ext fun m => Subtype.ext <|
    (congrArg f.1 (filtMod_act (h := E.act_full) hx m)).trans ((f.2.1 (𝔽.val x) m.1).trans (filtMod_act (h := F.act_full) hx ⟨f.1 m.1, _⟩).symm)

structure Short (f : maps E F) (g : maps F H) : Prop where
  zero (p) : ∀ x ∈ E.sec p, g.1 (f.1 x) = 0
  inj (p) : ∀ x ∈ E.sec p, f.1 x = 0 → x = 0
  mid (p) : ∀ y ∈ F.sec p, g.1 y = 0 → ∃ x ∈ E.sec p, f.1 x = y
  onto (p) : ∀ z ∈ H.sec p, ∃ y ∈ F.sec p, g.1 y = z

theorem Short.of_eq {f : maps E F} {g : maps F H} (i : Injective f.1) (a : ∀ p, (E.sec p).map f.1 = F.sec p ⊓ g.1.ker) (b : ∀ p, (F.sec p).map g.1 = H.sec p) :
    Short f g := ⟨fun p x m => ((a p).le ⟨x, m, rfl⟩).2, fun _ _ _ => (map_eq_zero_iff _ i).1, fun p _ m z => (a p).ge ⟨m, z⟩, fun p => (b p).ge⟩

theorem Short.map_zero {f : maps E F} {g : maps F H} (h : Short f g) : map f ≫ map g = 0 := by
  ext a ⟨x, m⟩
  exact (show E.full a ≤ LinearMap.ker (g.1 ∘ₗ f.1) from Submodule.span_le.2 fun _ ⟨p, _, _, x, m, e⟩ => by simp [← e, f.2.1, g.2.1, h.zero p x m]) m

theorem Short.isTri [BigLength R] {f : maps E F} {g : maps F H} (h : Short f g) : IsTri ((𝔸.of R).map (map f)) ((𝔸.of R).map (map g)) := by
  have key (W : ShortComplex (GrMod 𝒜 (ModuleCat.{0} R))) (h : ∀ a : 𝔽.nef, (W.map (GrMod.eval _ _ a.1)).ShortExact) : 𝔸.Short W := by
    have z {M : GrMod 𝒜 (ModuleCat.{0} R)} (h : ∀ a : 𝔽.nef, IsZero (M.obj a)) : 𝔸.negligible R M :=
      negligible_of_torsion fun i a m => (𝔽.absorbs a).imp fun n p => smul_of_eq_zero.1 <| by
        rw [Pairing.Tot.smul_of _ ((𝔸.form i).pow_mem n rfl) (add_comm ..), Pairing.Tot.of_eq_zero]
        exact (ModuleCat.subsingleton_of_isZero (h ⟨_, p⟩)).elim ..
    exact ⟨z fun a => (@isZero_kernel_of_mono _ _ _ _ _ _ (h a).mono_f _).of_iso (PreservesKernel.iso (GrMod.eval _ _ a.1) W.f),
      z fun a => ((ShortComplex.exact_iff_isZero_homology _).1 (h a).exact).of_iso (W.mapHomologyIso (GrMod.eval _ _ a.1)).symm,
      z fun a => (@isZero_cokernel_of_epi _ _ _ _ _ _ (h a).epi_g _).of_iso (PreservesCokernel.iso (GrMod.eval _ _ a.1) W.g)⟩
  refine 𝔸.isTri_of_short <| key (.mk (map f) (map g) h.map_zero) fun p => .mk' ((ShortComplex.moduleCat_exact_iff _).2 fun y z => ?_)
    ((ModuleCat.mono_iff_injective _).2 ((injective_iff_map_eq_zero _).2 fun x z => ?_)) ((ModuleCat.epi_iff_surjective _).2 fun y => ?_)
  · obtain ⟨x, m, e⟩ := h.mid p y.1 ((F.full_sec p).le y.2) (congrArg Subtype.val z)
    exact ⟨⟨x, (E.full_sec p).ge m⟩, Subtype.ext e⟩
  · exact Subtype.ext (h.inj p x.1 ((E.full_sec p).le x.2) (congrArg Subtype.val z))
  · obtain ⟨x, m, e⟩ := h.onto p y.1 ((H.full_sec p).le y.2)
    exact ⟨⟨x, (F.full_sec p).ge m⟩, Subtype.ext e⟩

end Filtered

variable [BigLength R]

variable (𝔽 R) in
structure Sheaf extends F : Filtered 𝔽 R where
  exact (g) : F.ExactAt g
  chi : PolyFun G
  finite (g) : moduleLength R (sec g) ≠ ⊤
  len_sec (g) : (moduleLength R (sec g)).toReal = chi g

namespace Sheaf

instance instCategory : Category.{0} (Sheaf 𝔽 R) where
  Hom E F := E.F.maps F.F
  id _ := ⟨.id, fun _ _ => rfl, fun _ _ m => m⟩
  comp f g := ⟨g.1 ∘ₗ f.1, by simp [f.2.1, g.2.1], fun p x m => g.2.2 p _ (f.2.2 p x m)⟩

instance instPreadditive : Preadditive (Sheaf 𝔽 R) where
  homGroup E F := inferInstanceAs (AddCommGroup (E.F.maps F.F))
  add_comp _ _ _ _ _ _ := Subtype.ext (LinearMap.comp_add ..)
  comp_add _ _ _ _ _ _ := rfl

abbrev lin {E F : Sheaf 𝔽 R} (f : E ⟶ F) : E.M →ₗ[R] F.M := Subtype.val f

variable (𝔽 R) in
abbrev toMod : Sheaf 𝔽 R ⥤ GrMod 𝒜 (ModuleCat.{0} R) := ⟨(·.mod), Filtered.map, fun _ => rfl, fun _ _ => rfl⟩

instance : (toMod 𝔽 R).Additive := ⟨rfl⟩

variable (E : Sheaf 𝔽 R)

abbrev complex : 𝔸.Mod R := ⟨(𝔸.of R).obj E.mod, fin_of_good (g := 0) fun n =>
  ⟨Filtered.good E.exact (0 + n • 𝔽.h), by have := E.finite (0 + n • 𝔽.h); rwa [← E.full_sec] at this⟩⟩

theorem hilbert_complex [FineAxes 𝔸] : hilbert E.complex = E.chi :=
  PolyFun.ext_ray 𝔸.h fun g => (𝔽.eventually_nef g).mono fun _ p =>
    (chi_of_good (Filtered.good E.exact ⟨_, p⟩)).trans (by have := E.len_sec ⟨_, p⟩; rwa [← E.full_sec] at this)

theorem homologyLength_cone_eq_zero_of_injective {E F : Sheaf 𝔽 R} {f : E ⟶ F} {C} {u : _ ⟶ C} (t : IsTri ((𝔸.of R).map ((toMod 𝔽 R).map f)) u) {p}
    (inj : ∀ x ∈ E.sec p, lin f x = 0 → x = 0) (j) (z : j ≠ 0) : C.hl p j = 0 := by
  have key {M N : GrMod 𝒜 (ModuleCat.{0} R)} {f : M ⟶ N} {u : _ ⟶ C} (t : IsTri ((𝔸.of R).map f) u) {a} (m : 𝔸.Good M a)
      (n : 𝔸.Good N a) (_ : Mono (f.app a)) (fin : elen (M.obj a) ≠ ⊤) : C.hl a j = 0 := by
    obtain ⟨x, y, e, v, w⟩ := exists_homologyLength_eq_add t a j
    rw [cohomologyLength_of_good₂ n, ite_eq_right z, eq_comm, add_eq_zero] at v
    rw [cohomologyLength_of_good₂ m] at w
    have := (Axes.good_iff.1 m).1; have := (Axes.good_iff.1 n).1
    rw [e, v.2, zero_add]
    split_ifs at w with k
    · rw [k, hrank_of_map_eq_imageLength, imageLength_of_mono] at w; exact (ENNReal.add_left_inj fin).1 (by rw [← w, zero_add])
    · exact (add_eq_zero.1 w.symm).1
  exact key t (Filtered.good E.exact p) (Filtered.good F.exact p) ((ModuleCat.mono_iff_injective _).2 ((injective_iff_map_eq_zero _).2 fun x z =>
    Subtype.ext (inj _ ((E.full_sec p).le x.2) (congrArg Subtype.val z)))) (by have := E.finite p; rwa [← E.full_sec p] at this)

end Sheaf
end FormsAsCovers.Near.Lift
