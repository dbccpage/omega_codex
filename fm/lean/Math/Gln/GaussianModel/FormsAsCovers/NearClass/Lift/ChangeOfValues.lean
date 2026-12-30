import Gln.GaussianModel.FormsAsCovers.NearClass.Lift.LengthIsomorphism
import Gln.GaussianModel.FormsAsCovers.NearClass.Lift.RegularModuleOperations

noncomputable section
namespace FormsAsCovers.Near.Lift.Carry
open CategoryTheory RamanujanBound Sheaf Grand Submodule GaussianFoundations.Laurent
open Grand.Lift (Carrier moduleProduct vec)
variable {G B 𝕊 A : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike 𝕊 B] [AddSubgroupClass 𝕊 B] {𝒜 : G → 𝕊} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} [Ring A] {𝔽 : Frame A 𝔸} {K R S M : Type} [OpField K] [Ring R] [Ring S] [AddCommGroup M] [Module R M] (c : Carry R S)

theorem acyclic {f : B →+* Module.End R M} {V : ℕ → Submodule R M} (h : Acyclic 𝔸 f fun k => (V k : Set M)) :
    Acyclic 𝔸 (c.ring.comp f) fun k => (c.sub (V k) : Set (c.obj M)) := fun a m z => by
  let p (T : Finset (Fin (r + 1))) : (_ → M) →ₗ[R] M := .proj T
  let q (T : Finset (Fin (r + 1))) := LinearMap.single R (fun _ => M) T
  obtain ⟨D, e⟩ : ∃ D : Module.End R _, ∀ T, p T ∘ₗ D = ∑ i ∈ T, Koszul.sign i T • (f (𝔸.x i) ∘ₗ p (T.erase i)) := ⟨.pi _, LinearMap.proj_pi _⟩
  have old v : D v = kos 𝔸 f v := funext fun T => by simpa [p, kos_apply] using congr($(e T) v)
  have new w T : c.up (p T) (c.up D w) = kos 𝔸 (c.ring.comp f) (fun T => c.up (p T) w) T := by
    rw [up_up, e]; simp [kos_apply, ← up_up]; rfl
  have val T : c.up (p T) (∑ U, c.up (q U) (a U)) = a T := by
    rw [map_sum, Fintype.sum_eq_single T fun U n => by simp [up_up, p, q, LinearMap.proj_comp_single_ne _ _ _ _ n.symm], up_up, LinearMap.proj_comp_single_same, up_id]
  have sum w : ∑ T, c.up (q T) (c.up (p T) w) = w := by
    simp only [up_up]; rw [← LinearMap.sum_apply, ← map_sum, show ∑ T, q T ∘ₗ p T = .id from LinearMap.ext fun v => by simpa [p, q] using Finset.univ_sum_single v, up_id]
  let Y := Submodule.pi .univ fun T : Finset (Fin (r + 1)) => V T.card
  have le : Y ⊓ D.ker ≤ Y.map D := fun v n => (h v (n.1 · trivial) ((old v).symm.trans n.2)).imp fun b k => ⟨fun T _ => k.1 T, (old b).trans k.2⟩
  have : ∑ U, c.up (q U) (a U) ∈ c.sub Y ⊓ (c.up D).ker := ⟨(c.sub Y).sum_mem fun U _ => c.up_mem (f := q U) (Y := Y) (X := V U.card) (fun _ n => le_comap_single_pi (fun T : Finset (Fin (r + 1)) => V T.card) n) (m U),
    (sum _).symm.trans (by simp only [new, val, z]; simp)⟩
  obtain ⟨w, n, k⟩ := c.sub_map.le (c.sub_mono le (c.sub_ker.ge this))
  exact ⟨fun T => c.up (p T) w, fun T => c.up_mem (X := Y) (f := p T) (fun _ n => n T trivial) n, funext fun T => by rw [← new, k, val]⟩

variable [BigLength R] [BigLength S] {E F H : Sheaf 𝔽 R}

variable (E) in
abbrev sheaf (k : ∀ g, c.Keeps (E.sec g)) : Sheaf 𝔽 S :=
  have e g : moduleLength S (c.sub (E.sec g)) = moduleLength R (E.sec g) := (moduleLength_congr (.ofInjective _ (c.injective (E.sec g).injective_subtype))).symm.trans (k g)
  { M := c.obj E.M
    act := c.ring.comp E.act
    sec g := c.sub (E.sec g)
    act_mem a := c.up_mem fun _ => E.act_mem a
    exact g := by have := c.acyclic (f := E.act.comp 𝔽.val) (V := fun k => E.sec (g + k • 𝔽.h)) (E.exact g); exact this
    chi := E.chi
    finite g := (e g).trans_ne (E.finite g)
    len_sec g := (congrArg _ (e g)).trans (E.len_sec g) }

variable {c} (a : ∀ g, c.Keeps (E.sec g)) (b : ∀ g, c.Keeps (F.sec g)) {f : E ⟶ F}

variable (f) in
def hom : c.sheaf E a ⟶ c.sheaf F b := ⟨c.up (lin f), fun x v =>
  (c.up_up ..).trans (congr(c.up $(LinearMap.ext (f := lin f ∘ₗ E.act x) (g := F.act x ∘ₗ lin f) (f.2.1 x)) v).trans (c.up_up ..).symm), fun g _ => c.up_mem (f.2.2 g)⟩

theorem hom_inj {p} (h : ∀ x ∈ E.sec p, lin f x = 0 → x = 0) (x) (m : x ∈ c.sub (E.sec p)) (z : c.up (lin f) x = 0) : x = 0 := by
  simpa using c.eq_on (f := .id) (g := 0) (X := E.sec p ⊓ (lin f).ker) (fun x m => h x m.1 m.2) (c.sub_ker.ge (mem_inf.2 ⟨m, z⟩))

theorem short (k) {g : F ⟶ H} (h : Filtered.Short f g) : Filtered.Short (hom a b f) (hom b k g) :=
  have mid p : (c.sub (E.sec p)).map (c.up (lin f)) = c.sub (F.sec p) ⊓ (c.up (lin g)).ker := c.sub_map.symm.trans <| .trans
    (congrArg c.sub (le_antisymm (a := (E.sec p).map (lin f)) (b := F.sec p ⊓ (lin g).ker)
      (map_le_iff_le_comap.2 fun x m => ⟨f.2.2 p x m, h.zero p x m⟩) fun y m => h.mid p y m.1 m.2)) c.sub_ker
  ⟨fun p x m => ((mid p).le ⟨x, m, rfl⟩).2, fun p => hom_inj (h.inj p), fun p _ m z => (mid p).ge ⟨m, z⟩,
    fun p => (c.sub_mono (Y := (F.sec p).map (lin g)) (h.onto p)).trans c.sub_map.le⟩

theorem exists_compare (𝕍 : Ambient 𝔽 K) (N) {M : Carrier K R} {M' : Carrier K S} (k) (e : c.obj M.V ≃ₗ[S] M'.V) (comm : ∀ x v, e (c.up (M.φ x) v) = M'.φ x (e v)) :
    ∃ u : c.sheaf (Source.sheaf 𝕍 N M) k ⟶ N.sheaf 𝕍 M', (∀ v i, lin u v i = e (c.up (.proj i : (ℕ → M.V) →ₗ[R] _) v)) ∧
      ∀ p, ∀ v ∈ c.sub (moduleProduct M.φ (N.sec p)), lin u v = 0 → v = 0 := by
  obtain ⟨u, val⟩ : ∃ u : c.obj (ℕ → M.V) →ₗ[S] ℕ → M'.V, ∀ v i, u v i = e (c.up (.proj i : (ℕ → M.V) →ₗ[R] _) v) :=
    ⟨.pi fun i => e.toLinearMap ∘ₗ c.up (.proj i), fun _ _ => rfl⟩
  have key p v (m : v ∈ c.sub (moduleProduct M.φ (N.sec p))) : u v ∈ moduleProduct M'.φ (N.sec p) ∧ (u v = 0 → v = 0) := by
    obtain ⟨F, s⟩ := N.seen p
    obtain ⟨w, n, frame⟩ := s.exists_frame (N.fg p)
    have := c.eq_on (f := ∑ k : F, vec M.φ (w k) ∘ₗ .proj k.1) (g := .id) (fun y m => by simpa using Grand.Lift.sum_vec_eq_of_mem_moduleProduct frame m) m
    simp only [map_sum, LinearMap.sum_apply, ← up_up, up_id] at this
    refine ⟨?_, fun z => this ▸ Finset.sum_eq_zero fun k _ => by rw [e.map_eq_zero_iff.1 ((val v k).symm.trans (congrFun z k)), map_zero]⟩
    rw [← this, map_sum]
    exact sum_mem fun k _ => (show ∀ x, u (c.up (vec M.φ (w k)) x) = vec M'.φ (w k) (e x) from
      fun x => funext fun i => by rw [val, up_up]; exact comm ..) _ ▸ Grand.Lift.vec_mem (n k) _
  have act x v : u (c.up (diag M.φ x) v) = diag M'.φ x (u v) := funext fun i => by rw [diag_apply, val, val, ← comm, up_up, up_up]; rfl
  exact ⟨⟨u, fun _ => act _, fun p v m => (key p v m).1⟩, val, fun p v m => (key p v m).2⟩

end FormsAsCovers.Near.Lift.Carry
