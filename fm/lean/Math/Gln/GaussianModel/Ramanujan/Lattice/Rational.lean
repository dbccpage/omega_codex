import Gln.GaussianModel.Ramanujan.Lattice.Defs

noncomputable section

namespace RamanujanBound

open Module
open scoped MatrixGroups

namespace Lat

variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O K] {n : ℕ}
  {A B C : Lat O K n}

theorem scale_le_self : A.scale 1 ≤ A := by simpa using scale_anti (A := A) zero_le_one

theorem sup_eq_of_level (l : A ≤ C) (l' : B ≤ C) (e : C.level ≤ A.level + 1) (h : ¬B ≤ A) : A ⊔ B = C :=
  eq_of_level_le (sup_le l l') (e.trans (level_strictMono (left_lt_sup.2 h)))

theorem exists_maximal {P : Lat O K n → Prop} (h : P A) (b : ∀ A, P A → A ≤ B) : ∃ A, P A ∧ ∀ C, P C → A ≤ C → A = C := by
  obtain ⟨_, ⟨A, h, rfl⟩, m⟩ := Int.exists_greatest_of_bdd (P := fun l => ∃ A, P A ∧ level A = l)
    ⟨B.level, fun _ ⟨A, h, e⟩ => e ▸ level_mono (b A h)⟩ ⟨_, A, h, rfl⟩
  exact ⟨A, h, fun C c l => eq_of_level_le l (m _ ⟨C, c, rfl⟩)⟩

theorem exists_minimal {P : Lat O K n → Prop} {l : ℤ} (h : P A) (b : ∀ A, P A → l ≤ level A) : ∃ A, P A ∧ ∀ C, P C → C ≤ A → C = A := by
  obtain ⟨_, ⟨A, h, rfl⟩, m⟩ := Int.exists_least_of_bdd (P := fun l => ∃ A, P A ∧ level A = l) ⟨l, fun _ ⟨A, h, e⟩ => e ▸ b A h⟩ ⟨_, A, h, rfl⟩
  exact ⟨A, h, fun C c l => eq_of_level_le l (m _ ⟨C, c, rfl⟩)⟩

theorem exists_step (l : A < B) : ∃ C, A ≤ C ∧ C ≤ B ∧ C.scale 1 ≤ A ∧ C.level = A.level + 1 := by
  obtain ⟨g, μ, rfl, rfl⟩ := exists_adapted A B
  rw [← diag_zero] at l ⊢
  simp only [lt_iff_le_not_ge, smul_le_smul, diag_le_diag] at l
  obtain ⟨i, h⟩ := not_forall.1 l.2
  refine ⟨g • diag O K (Pi.single i (-1)), ?_, ?_, ?_, by rw [level_smul]; simp⟩ <;>
    simp only [← smul_scale, scale_diag, smul_le_smul, diag_le_diag] <;> intro j <;> have := l.1 j <;>
    simp only [Pi.single_apply, Pi.zero_apply] at * <;> grind

theorem exists_level (h : A ≤ B) {l : ℤ} (a : A.level ≤ l) (b : l ≤ B.level) : ∃ C, A ≤ C ∧ C ≤ B ∧ C.level = l := by
  induction l, a using Int.leInduction with
  | base => exact ⟨A, le_rfl, h, rfl⟩
  | succ l _ ih =>
    obtain ⟨C, p, q, rfl⟩ := ih (by omega)
    obtain ⟨D, r, s, -, e⟩ := exists_step (q.lt_of_ne (by rintro rfl; omega))
    exact ⟨D, p.trans r, s, e⟩

theorem scale_le_of_succ (h : A ≤ B) (e : B.level = A.level + 1) : B.scale 1 ≤ A := by
  obtain ⟨C, -, s, t, e'⟩ := exists_step (h.lt_of_ne (by rintro rfl; omega))
  rwa [← eq_of_level_le s (by omega)]

end Lat

variable {F : Local} {k : Type} [Field k] [IsAlgClosed k] [Algebra F.𝔽 k] {n : ℕ}

namespace Local

theorem exists_of_pow_q {x : k} (e : x ^ F.q = x) : ∃ c : F.𝔽, algebraMap _ _ c = x := by
  obtain ⟨c, h⟩ := (Witt.σ_eq_self (x := Witt.teich (algebraMap F.𝔽 k) x)).1 (by rw [Witt.σ_teich, e])
  exact ⟨_, by simpa using congrArg Witt.res h⟩

theorem exists_subspace {U : Submodule k (Fin n → k)} (h : ∀ v ∈ U, v ^ F.q ∈ U) :
    ∃ V : Submodule F.𝔽 (Fin n → F.𝔽), Submodule.span k ((algebraMap F.𝔽 k ∘ ·) '' V) = U := by
  refine ⟨(U.restrictScalars F.𝔽).comap ((Algebra.linearMap F.𝔽 k).compLeft _), le_antisymm (Submodule.span_le.2 ?_) fun v m => ?_⟩
  · exact Set.image_subset_iff.2 fun _ => id
  have q := F.one_lt_q.ne_bot
  have wf := InvImage.wf (Function.support : (Fin n → k) → _) wellFounded_lt
  have key (v) (m : v ∈ U) (z : v ≠ 0) : ∃ w ∈ U, w ≠ 0 ∧ w ^ F.q = w ∧ w.support ⊆ v.support := by
    induction v using wf.induction with | _ v ih
    obtain ⟨i, z : v i ≠ 0⟩ := Function.ne_iff.1 z
    have m := U.smul_mem (v i)⁻¹ m
    by_cases e : ((v i)⁻¹ • v) ^ F.q = (v i)⁻¹ • v
    · exact ⟨_, m, Function.ne_iff.2 ⟨i, by simp [z]⟩, e, by simp [Set.subset_def]⟩
    have l : (((v i)⁻¹ • v) ^ F.q - (v i)⁻¹ • v).support ⊆ v.support := fun j => mt fun e => by simp_all
    exact (ih _ ⟨l, fun l => l z (by simp [z])⟩ (sub_mem (h _ m) m) (sub_ne_zero.2 e)).imp fun _ w => ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.trans l⟩
  induction v using wf.induction with | _ v ih
  obtain rfl | z := eq_or_ne v 0
  · exact zero_mem _
  obtain ⟨w, u, z, e, l⟩ := key v m z
  obtain ⟨i, z : w i ≠ 0⟩ := Function.ne_iff.1 z
  choose c e using fun i => exists_of_pow_q (congrFun e i)
  replace e : algebraMap F.𝔽 k ∘ c = w := funext e
  rw [← sub_add_cancel v ((v i / w i) • w)]
  refine add_mem (ih _ ⟨fun j => mt fun e => ?_, fun h => h (l z) (by simp [z])⟩ (sub_mem m (U.smul_mem _ u)))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, show algebraMap F.𝔽 k ∘ c ∈ U from e ▸ u, e⟩))
  simp [e, Function.notMem_support.1 fun h => l h e]

end Local

namespace Lat

variable {L M : F.WLat k n} {A B : Lat F.O F.K n} {g : GL (Fin n) F.K}

theorem extend_smul : (g • A).extend k = F.extendGL k g • A.extend k := map_smul ..

theorem extend_smul_std : (g • std F.O F.K n).extend k = F.extendGL k g • std _ _ n := map_smul_std ..

theorem extend_ofSub (V : Submodule F.𝔽 (Fin n → F.𝔽)) :
    (ofSub F.O g V).extend k = ofSub (F.W k) (F.extendGL k g) (Submodule.span k ((algebraMap F.𝔽 k ∘ ·) '' V)) :=
  map_ofSub _ _ (by simp) ..

theorem frob_ofSub (U : Submodule k (Fin n → k)) :
    frob (ofSub (F.W k) (F.extendGL k g) U) = ofSub (F.W k) (F.extendGL k g) (Submodule.span k ((· ^ F.q) '' (U : Set (Fin n → k)))) := by
  rw [ofSub_eq_smul, frob_smul, frob, map_ofSub _ (· ^ F.q) (by simp), map_one, ← ofSub_eq_smul]; rfl

theorem frob_ofSub_le {U V : Submodule k (Fin n → k)} :
    frob (ofSub (F.W k) (F.extendGL k g) U) ≤ ofSub (F.W k) (F.extendGL k g) V ↔ ∀ v ∈ U, v ^ F.q ∈ V := by
  rw [frob_ofSub, ofSub_le_ofSub, Submodule.span_le, Set.image_subset_iff]; rfl

theorem exists_extend_le (L : F.WLat k n) : ∃ A : Lat F.O F.K n, A.extend k ≤ L :=
  let ⟨a, l⟩ := exists_scale_le (std ..) L; ⟨(std ..).scale a, by simpa⟩

theorem exists_le_extend (L : F.WLat k n) : ∃ A : Lat F.O F.K n, L ≤ A.extend k :=
  let ⟨a, l⟩ := exists_scale_le L (std ..); ⟨(std ..).scale (-a), by simpa using scale_le_iff.1 l⟩

theorem exists_extend (h : L.frob ≤ L) : ∃ A : Lat F.O F.K n, A.extend k = L := by
  obtain ⟨⟨A, a⟩, B, b⟩ := And.intro L.exists_extend_le L.exists_le_extend
  obtain ⟨A, a, m⟩ := exists_maximal (P := fun A => A.extend k ≤ L) a fun _ l => (map_le_map _).1 (l.trans b)
  refine ⟨A, a.eq_of_not_lt fun l => ?_⟩
  obtain ⟨C, p, q, r, e⟩ := exists_step l
  obtain ⟨g, s⟩ := MulAction.exists_smul_eq (GL (Fin n) F.K) (std F.O F.K n) (A.scale (-1))
  have c : C ≤ L ⊓ (A.scale (-1)).extend k := le_inf q (by simpa using scale_le_iff.1 r)
  obtain ⟨U, u⟩ := exists_ofSub k (g := F.extendGL k g) (A := L ⊓ (A.scale (-1)).extend k)
    (le_trans (by simp [← extend_smul_std, s]) (p.trans c)) (by simp [← extend_smul_std, s])
  obtain ⟨V, rfl⟩ := Local.exists_subspace (F := F) (U := U) <| (frob_ofSub_le (g := g)).1 <| by
    rw [u, frob, map_inf]; exact inf_le_inf h (frob_extend _).le
  rw [← extend_ofSub] at u
  rw [← u] at c
  rw [← m _ (u.trans_le inf_le_left) ((map_le_map _).1 (p.trans c))] at c
  have := level_mono c
  omega

end Lat

end RamanujanBound
