import Gln.GaussianModel.Foundations.Lines.Space.Limits
import Gln.GaussianModel.Foundations.Ultralimits.Henkin

noncomputable section
namespace GaussianFoundations.Lines.Ind
open Filter Topology Function
namespace FinitelySupportedSums
variable {Ω : Lin} {I ι ι' κ κ' : Type} [Finite κ] [Finite κ']

variable (Ω I) in
abbrev FinsuppElements := I →₀ ((ℕ → Ω.M) → Ω.M)

def put (f : κ → I) : ((ℕ → Ω.M) → ι × κ → Ω.M) →+ (ι → FinsuppElements Ω I) :=
  .mk' (fun x i => place f fun k a => x a (i, k)) fun _ _ => funext fun _ => map_add (place f) ..

theorem put_finset_injective (F : Finset I) : Injective (put (Ω := Ω) (ι := ι) (Subtype.val : F → I)) := fun _ _ e =>
  funext₂ fun a p => congrFun₂ (place_injective Subtype.val_injective (congrFun e p.1)) p.2 a

theorem matrix_app_put (m : Mat ι ι') (f : κ → I) (x) : m.app (put (Ω := Ω) f x) = put f fun a => (m.left κ).app (x a) := by
  funext i; simp only [put, AddMonoidHom.mk'_apply, Mat.app_natural, Mat.left_app]; congr 1; funext k a
  exact (m.app_natural ((Pi.evalAddMonoidHom (fun _ => Ω.M) a).comp (Pi.evalAddMonoidHom (fun _ : κ => _) k)) (fun i k a => x a (i, k)) i).symm

variable [Finite ι] [Finite ι']

theorem put_comp_index (f : κ' → I) (g : κ → κ') (x) : put (Ω := Ω) (f ∘ g) x = put f fun a => ((Mat.push g).right ι).app (x a) := funext fun i =>
  (place_push f g _).symm.trans <| congrArg (place f) <| funext₂ fun k a => by
    simpa using ((Mat.push g).app_natural (Pi.evalAddMonoidHom _ a) (fun k a => x a (i, k)) k).symm

theorem eventually_exists_put_eq (z : ι → FinsuppElements Ω I) : ∀ᶠ F : Finset I in atTop, ∃ x, put (Subtype.val : F → I) x = z :=
  (eventually_all.2 fun i => eventually_ge_atTop (z i).support).mono fun F h => ⟨fun a p => z p.1 p.2 a, funext fun i =>
    place_restrict Subtype.val_injective fun k n => Finsupp.notMem_support_iff.1 fun m => n ⟨⟨k, h i m⟩, rfl⟩⟩

omit [Finite ι] in
theorem exists_generic (A : Ω.Sub κ) : ∃ x : (ℕ → Ω.M) → κ → Ω.M, (∀ a, x a ∈ A) ∧ ∀ B : Ω.Sub κ, (∀ a, x a ∈ B) → A ≤ B := by
  classical
  obtain ⟨e, i⟩ := exists_injective_nat κ
  refine ⟨fun a => if a ∘ e ∈ A then a ∘ e else 0, fun a => by dsimp only; split <;> simp [*], fun B h y m => ?_⟩
  obtain ⟨a, rfl⟩ := i.surjective_comp_right y
  simpa only [m, ite_true] using h a

variable [Ranked Ω] {ε δ : ℝ} {z : ι → FinsuppElements Ω I} {G H : AddSubgroup (ι → FinsuppElements Ω I)}

def Near (ε : ℝ) (z : ι → FinsuppElements Ω I) (H : AddSubgroup (ι → FinsuppElements Ω I)) : Prop :=
  ∀ᶠ F : Finset I in atTop, ∃ (A B : Ω.Sub (ι × F)) (x : _), put Subtype.val x = z ∧ (∀ a, x a ∈ A) ∧
    (∀ y, (∀ a, y a ∈ B) → put Subtype.val y ∈ H) ∧ exc A B ≤ ε

theorem Near.mono (h : Near ε z G) (l : G ≤ H) (e : ε ≤ δ) : Near δ z H :=
  Eventually.mono h fun _ ⟨A, B, x, p, a, b, c⟩ => ⟨A, B, x, p, a, fun y m => l (b y m), c.trans e⟩

theorem Near.inf (h : Near ε z G) (k : Near δ z H) : Near (ε + δ) z (G ⊓ H) := by
  filter_upwards [h, k] with F ⟨A, B, x, p, a, b, c⟩ ⟨A', B', x', p', a', b', c'⟩
  obtain rfl := put_finset_injective F (p.trans p'.symm)
  exact ⟨A ⊓ A', B ⊓ B', x, p, fun n => ⟨a n, a' n⟩, fun y m => ⟨b y fun n => (m n).1, b' y fun n => (m n).2⟩, by grw [excess_inf_inf, c, c']⟩

theorem Near.map (h : Near ε z H) (m : Mat ι ι') : Near ε (m.app z) (H.map m.app) := by
  filter_upwards [h] with F ⟨A, B, x, p, a, b, c⟩
  refine ⟨A.map (m.left F), B.map (m.left F), _, p ▸ (matrix_app_put ..).symm, fun n => ⟨_, a n, rfl⟩, fun y k => ?_, (excess_map_le₃ ..).trans c⟩
  choose w k e using k
  exact ⟨_, b w k, by simp only [matrix_app_put, e]⟩

theorem Near.comap {m : Mat ι ι'} {H} (h : Near ε (m.app z) H) : Near ε z (H.comap m.app) := by
  filter_upwards [h, eventually_exists_put_eq z] with F ⟨A, B, x, p, a, b, c⟩ ⟨w, e⟩
  obtain rfl := put_finset_injective F (p.trans (e ▸ matrix_app_put m _ w))
  exact ⟨A.comap (m.left F), B.comap (m.left F), w, e, a, fun y k => by rw [AddSubgroup.mem_comap, matrix_app_put]; exact b _ k, (excess_comap_le₄ ..).trans c⟩

theorem Near.trans (h : Near ε z G) (k : ∀ w ∈ G, Near δ w H) : Near (ε + δ) z H := by
  obtain ⟨F, A, B, x, rfl, a, b, c⟩ := h.exists
  obtain ⟨w, m, gen⟩ := exists_generic B
  filter_upwards [k _ (b w m), eventually_factor (Subtype.val : F → I)] with F' ⟨A', B', x', p', a', b', c'⟩ ⟨g, e⟩
  rw [← e, put_comp_index] at p' ⊢
  obtain rfl := put_finset_injective F' p'
  refine ⟨A.map ((Mat.push g).right ι), B', _, rfl, fun n => ⟨_, a n, rfl⟩, b', ?_⟩
  grw [GaussianFoundations.excess_triangle₄ _ (B.map ((Mat.push g).right ι)), excess_map_le₃, c, Lin.Sub.map_le_iff.2 (gen (A'.comap _) a'), c']

variable (Ω I) in
abbrev lin : Lin where
  M := FinsuppElements Ω I
  IsSub {ι} H := ∀ [Finite ι], ∀ z ∈ H, Near 0 z H
  top := fun z _ => (eventually_exists_put_eq z).mono fun _ ⟨x, e⟩ => ⟨⊤, ⊤, x, e, by simp⟩
  inf h k := fun z m => by simpa using (h z m.1).inf (k z m.2)
  map f _ h := fun _ ⟨z, m, e⟩ => e ▸ (h z m).map f
  comap _ _ h := fun _ m => (h _ m).comap

variable (Ω I) in
def null : Null (lin Ω I) where
  le X Y := ∀ ε > 0, ∀ z ∈ X, Near ε z Y.group
  of_le {_ _ X _} l _ p z m := (X.isSub z m).mono l p.le
  trans h k ε p z m := add_halves ε ▸ (h _ (half_pos p) z m).trans (k _ (half_pos p))
  le_inf h k ε p z m := add_halves ε ▸ (h _ (half_pos p) z m).inf (k _ (half_pos p) z m)
  map f _ _ h ε p := fun _ ⟨z, m, e⟩ => e ▸ (h ε p z m).map f
  comap _ _ _ h ε p _ m := (h ε p _ m).comap

def elts (X : Ind Ω I) : AddSubgroup (Unit → FinsuppElements Ω I) :=
  ⨅ a, X.group.comap ((Finsupp.mapRange.addMonoidHom (Pi.evalAddMonoidHom _ a)).comp (Pi.evalAddMonoidHom _ ()))

omit [Ranked Ω] in
theorem placement_mem_elements {X : Ind Ω I} {f : κ → I} {x} : put f x ∈ elts X ↔ ∀ a, x a ∈ (X.part f).right Unit := by
  have := Fintype.ofFinite κ
  simp only [elts, AddSubgroup.mem_iInf, AddSubgroup.mem_comap, AddMonoidHom.comp_apply, Pi.evalAddMonoidHom_apply, put, AddMonoidHom.mk'_apply,
    place_apply, map_sum]
  simp [place_apply, Unique.forall_iff]; rfl

def union (X : Ind Ω I) : (lin Ω I).Sub Unit := ⟨elts X, fun z m =>
  (eventually_exists_put_eq z).mono fun _ ⟨x, e⟩ => ⟨_, _, x, e, placement_mem_elements.1 (e ▸ m), fun _ => placement_mem_elements.2, (excess_self₃ _).le⟩⟩

theorem excess_right_unit (A B : Ω.Sub κ) : exc (A.right Unit) (B.right Unit) = exc A B := by
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, show A.right Unit ⊓ B.right Unit = (A ⊓ B).right Unit by ext; simp [forall_and]]; simp

variable [Complete Ω]

theorem le_of_null {X Y : Ind Ω I} (h : (null Ω I).le (union X) (union Y)) : X ≤ Y := le_iff.2 fun F => by
  refine excess_eq_zero₂.1 (le_antisymm (le_of_forall_gt_imp_ge_of_dense fun ε p => ?_) (exc_nonneg _ _))
  obtain ⟨w, m, gen⟩ := exists_generic (X.on F)
  obtain ⟨G, ⟨A, B, x, q, a, b, c⟩, g, e⟩ := ((h ε p (put Subtype.val fun n (p : Unit × F) => w n p.2)
    (placement_mem_elements.2 fun n => Lin.Sub.mem_right.2 fun _ => m n)).and (eventually_factor (Subtype.val : F → I))).exists
  rw [← e, put_comp_index] at q
  obtain rfl := put_finset_injective G q
  obtain ⟨y, n, gen'⟩ := exists_generic B
  let u : Mat F (Unit × G) := ((Mat.push g).right Unit).comp (.pull Prod.snd)
  refine (excess_mono₃ (gen (A.comap u) (by simpa [u] using a)) fun z k => ?_).trans ((excess_comap_le₄ u A B).trans c)
  simpa [u, place_push, e] using gen' _ (placement_mem_elements.1 (b y n)) k

theorem null_sup (X Y : Ind Ω I) : (null Ω I).le (union (X ⊔ Y)) (union X ⊔ union Y) := fun ε p z m => by
  obtain ⟨F, x, rfl⟩ := (eventually_exists_put_eq z).exists
  filter_upwards [Metric.tendsto_nhds.1 (tendsto_part_sup X Y (Subtype.val : F → I)) ε p, eventually_factor (Subtype.val : F → I)] with G d ⟨g, e⟩
  refine ⟨(((X ⊔ Y).on F).map (.push g)).right Unit, (X.on G ⊔ Y.on G).right Unit, _, (e ▸ put_comp_index _ g x).symm, fun a => ?_, fun y k => ?_, ?_⟩
  · exact Lin.Sub.mem_right.2 fun u => ⟨_, Lin.Sub.mem_right.1 (placement_mem_elements.1 m a) u, by simp⟩
  · choose u hu v hv s using fun a => Lin.Sub.mem_sup.1 (Lin.Sub.mem_right.1 (k a) ())
    refine Lin.Sub.mem_sup.2 ⟨put Subtype.val fun a p => u a p.2, placement_mem_elements.2 fun a => Lin.Sub.mem_right.2 fun _ => hu a,
      put Subtype.val fun a p => v a p.2, placement_mem_elements.2 fun a => Lin.Sub.mem_right.2 fun _ => hv a, ?_⟩
    rw [← map_add]; exact congrArg _ (funext₂ fun a p => congrFun (s a) p.2)
  · rw [excess_right_unit]; grw [← d, ← excess_le_dist₂ ((X ⊔ Y).on F) _ |>.trans_eq (dist_comm ..), ← excess_map_le₃ (.push g) ((X ⊔ Y).on F)]
    refine excess_mono₃ le_rfl (Lin.Sub.map_le_iff.2 ?_); rw [← e, part_comp, part_of Subtype.val_injective]

end FinitelySupportedSums

open FinitelySupportedSums in
theorem elements (Ω : Lin) (I : Type) [Ranked Ω] [Complete Ω] :
    ∃ (M : Type) (_ : AddCommGroup M) (e : BoundedLatticeHom (Ind Ω I) (AddSubgroup M)), Injective e := by
  let N := null Ω I
  have i (X Y : Ind Ω I) : union (X ⊓ Y) = union X ⊓ union Y := by ext; simp [union, elts, AddSubgroup.mem_iInf, ← forall_and]; exact forall_congr' fun _ => mem_inf
  have t : union (⊤ : Ind Ω I) = ⊤ := top_unique fun _ _ => AddSubgroup.mem_iInf.2 fun _ => mem_top
  have b : union (⊥ : Ind Ω I) = ⊥ := bot_unique fun z m => Lin.Sub.mem_bot.2 <| by
    ext _ k a; exact DFunLike.congr_fun (mem_bot.1 (AddSubgroup.mem_iInf.1 m a)) k
  have s (X Y) : N.proj (union (X ⊔ Y)) = N.proj (union X ⊔ union Y) := N.proj_eq_iff.2 ⟨null_sup X Y, N.of_le ((Monotone.of_map_inf i).le_map_sup X Y)⟩
  exact ⟨Unit → N.Quot.M, inferInstance, ⟨⟨⟨fun X => (N.proj (union X)).group, fun X Y => by rw [s, Hom.map_sup]; rfl⟩,
    fun X Y => by simp only [i, Hom.map_inf]; rfl⟩, by simp only [t, Lax.map_top]; rfl, by simp only [b, Lax.map_bot]; rfl⟩,
    fun X Y e => (N.proj_eq_iff.1 (Lin.Sub.ext (SetLike.ext_iff.1 e :))).elim fun a b => (le_of_null a).antisymm (le_of_null b)⟩

end GaussianFoundations.Lines.Ind
