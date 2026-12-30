import Gln.GaussianModel.SteinbergForms.Definite.Traces.BuildingEulerCharacteristic

noncomputable section
namespace SteinbergForms.Definite.Wang.Twisted
open Unitary.Building (periods mean mean_apply step step_mem le_periods sum_option_zmod_const next IsModule)
open Minors (faceStabiliser)
open Definite.Traces MeasureTheory Finset Module
set_option maxSynthPendingDepth 3

theorem le_map_self {V : Type} [AddCommGroup V] [Module ℝ V] {Z : Submodule ℝ V} [FiniteDimensional ℝ Z] {T : End ℝ V} (h : ∀ φ ∈ Z, T φ ∈ Z)
    (k : ∀ φ ∈ Z, T φ = 0 → φ = 0) : Z ≤ Z.map T := fun φ p =>
  let ⟨ψ, e⟩ := (LinearMap.injective_iff_surjective (f := T.restrict h)).1
    ((injective_iff_map_eq_zero _).2 fun φ z => Subtype.ext (k φ φ.2 (congrArg Subtype.val z))) ⟨φ, p⟩
  ⟨ψ, ψ.2, congrArg Subtype.val e⟩

variable [Datum] {U : Wide} {e : LeafGroup → ℝ} (t : IsTest U e)

abbrev imageAt {S : Fin 2 → Finset (Fin n)} (ne : ∀ i, (S i).Nonempty) : Submodule ℝ (forms Γ.diag) := ((frameAt U ne).op Γ.diag (tame t)).range

instance {S} (ne) : FiniteDimensional ℝ (imageAt t (S := S) ne) := (finrank_range ne t).1

theorem rooms_injective : Function.Injective rooms := fun _ _ e => Subtype.ext (funext fun x => congrFun₂ e x.2 x.1)

theorem mem_imageAt {S ne φ} : φ ∈ imageAt t (S := S) ne ↔ rooms φ ∈ space t ∧ rooms φ ∈ fixed (parahoric S) := by
  rw [Submodule.eq_of_le_of_finrank_le (S₁ := imageAt t ne) (S₂ := (invariants t S).map (form t)) _ ((Submodule.finrank_map_le ..).trans (finrank_range ne t).2.ge)]
  · exact ⟨by rintro ⟨φ, p, rfl⟩; exact ⟨φ.2, p⟩, fun ⟨p, q⟩ => ⟨⟨_, p⟩, q, rfl⟩⟩
  refine (le_map_self (Z := imageAt t ne) (T := (frameAt U ne).op Γ.diag (tame t)) (fun φ _ => ⟨φ, rfl⟩) fun _ => Frame.eq_zero _ _ t).trans ?_
  rintro _ ⟨φ, p, rfl⟩
  exact ⟨⟨_, φ, fixed_le S (op_fixed ne _ p), congrArg rooms (op_eq_smooth ne t (op_fixed ne _ p)).symm⟩, op_fixed ne (tame t) ⟨φ, rfl⟩, rfl⟩

variable (zero : ∫ u, e u = 0)
include zero

theorem euler_of_le {N} (mod : IsModule N) (le : N ≤ space t) : (finrank ℝ ↥(⨅ s : Fin 2 × Fin n, (mod.op (s.1, s.2 - 1)).ker) : ℝ) =
    ∑ S ∈ faces 0, (finrank ℝ ((fixed (parahoric S)).comap N.subtype) : ℝ) - ∑ S ∈ faces 1, (finrank ℝ ((fixed (parahoric S)).comap N.subtype) : ℝ) := by
  have := Submodule.finiteDimensional_of_le le
  let j := Submodule.inclusion le
  let B := (dot Γ.diag).compl₁₂ (form t ∘ₗ j) (form t ∘ₗ j)
  have pos (x) : 0 ≤ B x x := integral_nonneg fun _ => mul_self_nonneg _
  have inj {x} (h : j x = 0) : x = 0 := Subtype.ext (congrArg Subtype.val h :)
  have definite (x) (h : B x x = 0) : x = 0 := inj (form_eq_zero t (eq_zero_of_dot h))
  have free (i φ) (h : ∀ k, mod.op (i, k) φ = φ) : φ = 0 := inj (free t zero i _ fun k => congrArg j (h k))
  have hecke (i) := mod.isHecke (j := i) (fun x z => ⟨B, ⟨fun _ _ => dot_comm .., pos, fun _ x y => dot_mean t _ (j x) (j y)⟩, mt (definite x) z⟩) (free i)
  refine (euler_of_hecke (fun s => mod.op (s.1, s.2 - 1)) hecke (fun _ _ z => mod.op_comm fun _ _ => Pi.mulSingle_commute z ..) (B := B)
    ⟨fun _ _ => dot_comm .., pos, fun _ x y => dot_mean t _ (j x) (j y)⟩ definite).symm.trans ?_
  let J (S : Fin 2 → Finset (Fin n)) : Finset (Fin 2 × Fin n) := {s | s.2 ∉ S s.1}
  have fix {S} {φ : N} (h : φ.1 ∈ fixed (parahoric S)) (s) (z : s.2 + 1 ∉ S s.1) : mod.op s φ = φ := Subtype.ext <| funext fun x => by
    rw [IsModule.op_val, mean_apply, sum_congr rfl (f := fun k => φ.1 (x * step s k)) (g := fun _ => φ.1 x) fun k _ => h (step_mem z k) x, sum_option_zmod_const, inv_smul_smul₀ (by positivity)]
  have eq (S) : ((J S).inf fun s => (mod.op (s.1, s.2 - 1)).range) = (fixed (parahoric S)).comap N.subtype := Submodule.ext fun φ => Submodule.mem_finsetInf.trans
    ⟨fun h => le_periods (mod.level _ φ.2) fun s z => by
      obtain ⟨ψ, rfl⟩ := h (next s) (mem_filter.2 ⟨mem_univ _, z⟩)
      simpa using congrArg Subtype.val (mod.op_op s ψ), fun h s z => ⟨φ, fix h _ (by simpa [J] using z)⟩⟩
  simp only [faces, sum_filter, ← sum_sub_distrib]
  refine (Fintype.sum_bijective J (Function.bijective_iff_has_inverse.2 ⟨fun J i => {k | (i, k) ∉ J}, fun _ => by simp [J], fun _ => by simp [J]⟩) _ _ fun S => ?_).symm
  rw [eq]
  by_cases! ne : ∀ i, (S i).Nonempty
  · have c : #(J S) + ∑ i, #(S i) = 2 * n := by
      rw [card_filter, Fintype.sum_prod_type, ← sum_add_distrib, sum_congr rfl (g := fun _ => n), sum_const]; · rfl
      exact fun i _ => by rw [← card_filter]; simpa [filter_not, compl_eq_univ_sdiff] using card_compl_add_card (S i)
    rw [neg_one_pow_eq_pow_mod_two, show #(J S) % 2 = (∑ i, #(S i)) % 2 by omega]
    obtain h | h := Nat.mod_two_eq_zero_or_one (∑ i, #(S i)) <;> simp only [h, ne] <;> simp
  obtain ⟨i, z⟩ := ne
  rw [((fixed (parahoric S)).comap N.subtype).eq_bot_iff.2 fun φ h => free i φ fun k => fix h _ (by simp [z])]; simp

theorem map_steinberg_le {T : End ℝ (forms Γ.diag)} {L : End ℝ (AllPlacesGroup → ℝ)} {r : _ → ℝ} (comm : ∀ k φ, T (move (1, k) φ) = move (1, k) (T φ))
    (keeps : ∀ {S} ne, ∀ φ ∈ imageAt t (S := S) ne, T φ ∈ imageAt t ne) (inj : ∀ {S} ne, ∀ φ ∈ (imageAt t (S := S) ne).map T, T φ = 0 → φ = 0)
    (val : ∀ {S} ne, ∀ φ ∈ imageAt t (S := S) ne, (T φ).1 = L φ.1) (rank : ∀ {S} ne, r S = finrank ℝ ((imageAt t (S := S) ne).map T)) :
    (finrank ℝ ((steinberg e).map L) : ℝ) ≤ ∑ S ∈ faces 0, r S - ∑ S ∈ faces 1, r S := by
  have all (_ : Fin 2) := univ_nonempty (α := Fin n)
  have mem {φ} : φ ∈ imageAt t all ↔ rooms φ ∈ space t := (mem_imageAt t).trans (and_iff_left_of_imp fun h => parahoric_univ ▸ space_le t h)
  have av (s φ) : mean s (rooms (T φ)) = rooms (T (average s φ)) := by rw [← rooms_average]; simp only [Traces.average, map_smul, map_sum, comm]
  obtain ⟨N, iff⟩ : ∃ N : Submodule ℝ _, ∀ {x}, x ∈ N ↔ ∃ φ ∈ imageAt t all, rooms (T φ) = x := ⟨(imageAt t all).map (rooms ∘ₗ T), .rfl⟩
  have le : N ≤ space t := fun _ h => by obtain ⟨φ, p, rfl⟩ := iff.1 h; exact mem.1 (keeps _ _ p)
  have mod : IsModule N := ⟨fun _ h => space_le t (le h), fun s _ h => by
    obtain ⟨φ, p, rfl⟩ := iff.1 h
    exact iff.2 ⟨_, mem.2 (rooms_average s φ ▸ (isModule t).stable s _ (mem.1 p)), (av s φ).symm⟩⟩
  have eq {k} (S) (p : S ∈ faces k) : r S = finrank ℝ ((fixed (parahoric S)).comap N.subtype) := by
    have ne : ∀ i, (S i).Nonempty := by rw [faces, mem_filter] at p; exact p.2.1
    suffices ((imageAt t ne).map T).map rooms = N ⊓ fixed (parahoric S) by
      rw [rank ne, ← N.finrank_map_subtype_eq, Submodule.map_comap_subtype, ← this, (Submodule.equivMapOfInjective _ rooms_injective _).finrank_eq]
    refine le_antisymm ?_ fun _ ⟨h, k⟩ => ?_
    · rintro _ ⟨_, ⟨φ, p, rfl⟩, rfl⟩
      exact ⟨iff.2 ⟨φ, mem.2 ((mem_imageAt t).1 p).1, rfl⟩, ((mem_imageAt t).1 (keeps _ _ p)).2⟩
    obtain ⟨φ, p, rfl⟩ := iff.1 h
    exact ⟨_, Submodule.map_mono inf_le_right (le_map_self (Z := (imageAt t all).map T ⊓ imageAt t ne)
      (by rintro _ ⟨⟨φ, p, rfl⟩, q⟩; exact ⟨⟨_, keeps _ _ p, rfl⟩, keeps _ _ q⟩) (fun _ p => inj _ _ p.1) ⟨⟨φ, p, rfl⟩, (mem_imageAt t).2 ⟨le h, k⟩⟩), rfl⟩
  have := Submodule.finiteDimensional_of_le le
  rw [sum_congr rfl eq, sum_congr rfl eq, ← euler_of_le t zero mod le, Nat.cast_le]
  refine (Submodule.finrank_mono ((Submodule.map_span_le ..).2 ?_)).trans (Submodule.finrank_map_le ((forms Γ.diag).subtype ∘ₗ form t ∘ₗ Submodule.inclusion le) _)
  rintro _ ⟨φ, h, rfl⟩
  lift φ to forms Γ.diag using ⟨h.continuous, h.periodic⟩
  have p : rooms φ ∈ fixed (faceStabiliser .univ) := fun k z x => funext fun g => h.level g z x
  refine ⟨⟨_, iff.2 ⟨smooth t φ, ⟨φ, rfl⟩, rfl⟩⟩, (Submodule.mem_iInf _).2 fun s => Subtype.ext ((av ..).trans ?_),
    (val all (smooth t φ) ⟨φ, rfl⟩).trans (congrArg L (funext (smooth_eq t p)))⟩
  have z (s) : average s φ = 0 := Subtype.ext <| funext fun x => (congrFun₂ (rooms_average s φ) x.2 x.1).trans <|
    (Unitary.Building.map_mean (.proj x.1) s (rooms φ) x.2).symm.trans (congrFun (h.mean_eq x.1 s) x.2)
  rw [rooms_injective ((rooms_average ..).trans (smooth_average t p _).2.symm), z]; simp

end SteinbergForms.Definite.Wang.Twisted
