import Gln.GaussianModel.RankTwo.FatPointMass.Hamming
import Gln.GaussianModel.MaassForms.RichFields.SiteRelations

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Equiv Finset

variable {Ω Ω' : Lin} [Sited Ω] [Sited Ω'] {S T : Set Site} {k F : SubField Ω} {C N A C' N' A' : Ω.Sub Unit} {σ : Type*}

variable (Ω) in
def SubsystemClass.setoid : Setoid (Ω.Sub Unit × Ω.Sub Unit × Ω.Sub Unit) where
  r p q := ∃ g, perm g p.1 = q.1 ∧ perm g p.2.1 = q.2.1 ∧ perm g p.2.2 = q.2.2
  iseqv := ⟨fun _ => ⟨1, by simp⟩, fun ⟨g, a, b, c⟩ => ⟨g⁻¹, by simp [← a, ← b, ← c]⟩, fun ⟨g, a⟩ ⟨h, b⟩ => ⟨h * g, by simp [perm_mul, a, b]⟩⟩

variable (Ω) in
def SubsystemClass : Type := Quotient (SubsystemClass.setoid Ω)

def subsystemClassMk (C N A : Ω.Sub Unit) : SubsystemClass Ω := Quotient.mk _ (C, N, A)

theorem subsystem_eq_iff : subsystemClassMk C N A = subsystemClassMk C' N' A' ↔ ∃ g, perm g C = C' ∧ perm g N = N' ∧ perm g A = A' := Quotient.eq (r := SubsystemClass.setoid Ω)

@[simp] theorem subsystemClassMk_perm (g) (C N A : Ω.Sub Unit) : subsystemClassMk (perm g C) (perm g N) (perm g A) = subsystemClassMk C N A := (subsystem_eq_iff.2 ⟨g, rfl, rfl, rfl⟩).symm

namespace SubsystemClass
variable (X Y : SubsystemClass Ω)

@[irreducible] def part : Ω.Sub Unit := (Quotient.out X).1
@[irreducible] def source : Ω.Sub Unit := (Quotient.out X).2.1
@[irreducible] def kernel : Ω.Sub Unit := (Quotient.out X).2.2

@[simp] theorem subsystemClassMk_part : subsystemClassMk X.part X.source X.kernel = X := by unfold part source kernel; exact Quotient.out_eq X

theorem exists_perm (C N A : Ω.Sub Unit) : ∃ g, (subsystemClassMk C N A).part = perm g C ∧ (subsystemClassMk C N A).source = perm g N ∧ (subsystemClassMk C N A).kernel = perm g A :=
  (subsystem_eq_iff.1 (subsystemClassMk_part (subsystemClassMk C N A)).symm).imp fun _ h => ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩

theorem exists_rep : ∃ C N A, subsystemClassMk C N A = X := ⟨_, _, _, X.subsystemClassMk_part⟩

theorem exists_sites (C N A : Ω.Sub Unit) : ∃ S : Set Site, S.Countable ∧ On S C ∧ On S N ∧ On S A :=
  Site.exists_large ((eventually_on C).and ((eventually_on N).and (eventually_on A)))

theorem exists_off (s : S.Countable) : ∃ (C N A : _) (T : Set Site), T.Countable ∧ Disjoint S T ∧ On T C ∧ On T N ∧ On T A ∧ subsystemClassMk C N A = X := by
  obtain ⟨C, N, A, rfl⟩ := X.exists_rep
  obtain ⟨T, t, c, n, a⟩ := exists_sites C N A
  obtain ⟨g, d⟩ := Site.exists_disjoint t s
  exact ⟨_, _, _, _, t.image g, d, On.image c g, On.image n g, On.image a g, subsystemClassMk_perm ..⟩

theorem exists_pair : ∃ (C N A C' N' A' : _) (S : Set Site), S.Countable ∧ On S C ∧ On S N ∧ On S A ∧ On Sᶜ C' ∧ On Sᶜ N' ∧ On Sᶜ A' ∧
    subsystemClassMk C N A = X ∧ subsystemClassMk C' N' A' = Y := by
  obtain ⟨C, N, A, S, s, -, c, n, a, rfl⟩ := X.exists_off Set.countable_empty
  obtain ⟨C', N', A', T, -, d, c', n', a', rfl⟩ := Y.exists_off s
  exact ⟨_, _, _, _, _, _, S, s, c, n, a, On.compl c' d, On.compl n' d, On.compl a' d, rfl, rfl⟩

theorem exists_perm_pair {D M B D' M' B' : Ω.Sub Unit} (c : On S C) (n : On S N) (a : On S A) (c' : On Sᶜ C') (n' : On Sᶜ N') (a' : On Sᶜ A')
    (d : On T D) (m : On T M) (b : On T B) (d' : On Tᶜ D') (m' : On Tᶜ M') (b' : On Tᶜ B') (e : subsystemClassMk C N A = subsystemClassMk D M B) (e' : subsystemClassMk C' N' A' = subsystemClassMk D' M' B') :
    ∃ g, perm g C = D ∧ perm g N = M ∧ perm g A = B ∧ perm g C' = D' ∧ perm g N' = M' ∧ perm g A' = B' := by
  obtain ⟨g, rfl, rfl, rfl⟩ := subsystem_eq_iff.1 e
  obtain ⟨h, rfl, rfl, rfl⟩ := subsystem_eq_iff.1 e'
  rw [on_perm] at d m b d' m' b'
  obtain ⟨U, u, x, y, z⟩ := exists_sites C N A
  obtain ⟨U', u', x', y', z'⟩ := exists_sites C' N' A'
  obtain ⟨f, p, q⟩ := Site.exists_glue₂ (S := U ∩ (S ∩ g ⁻¹' T)) (T := U' ∩ (Sᶜ ∩ h ⁻¹' Tᶜ)) (u.mono Set.inter_subset_left) (u'.mono Set.inter_subset_left) g h
    (by grind) (by grind)
  exact ⟨f, On.congr (On.inter x (On.inter c d)) p, On.congr (On.inter y (On.inter n m)) p, On.congr (On.inter z (On.inter a b)) p,
    On.congr (On.inter x' (On.inter c' d')) q, On.congr (On.inter y' (On.inter n' m')) q, On.congr (On.inter z' (On.inter a' b')) q⟩

theorem exists_mul : ∃ Z Z' : SubsystemClass Ω, ∀ S C N A C' N' A', On S C → On S N → On S A → On Sᶜ C' → On Sᶜ N' → On Sᶜ A' → X = subsystemClassMk C N A → Y = subsystemClassMk C' N' A' →
    Z = subsystemClassMk (C ⊓ C') (N ⊓ N') (A ⊔ A') ∧ Z' = subsystemClassMk (C ⊓ N' ⊔ N ⊓ C') (N ⊓ N') (A ⊔ A') := by
  obtain ⟨C, N, A, C', N', A', S, -, c, n, a, c', n', a', rfl, rfl⟩ := exists_pair X Y
  refine ⟨subsystemClassMk (C ⊓ C') (N ⊓ N') (A ⊔ A'), subsystemClassMk (C ⊓ N' ⊔ N ⊓ C') (N ⊓ N') (A ⊔ A'), fun T D M B D' M' B' d m b d' m' b' e e' => ?_⟩
  obtain ⟨g, h⟩ := exists_perm_pair c n a c' n' a' d m b d' m' b' e e'
  constructor <;> exact subsystem_eq_iff.2 ⟨g, by simp [h]⟩

@[irreducible] def mul : SubsystemClass Ω := (exists_mul X Y).choose
@[irreducible] def add : SubsystemClass Ω := (exists_mul X Y).choose_spec.choose

instance instMul : Mul (SubsystemClass Ω) := ⟨mul⟩

instance instAdd : Add (SubsystemClass Ω) := ⟨add⟩

instance inst : One (SubsystemClass Ω) := ⟨subsystemClassMk ⊤ ⊤ ⊥⟩
instance instZero : Zero (SubsystemClass Ω) := ⟨subsystemClassMk ⊥ ⊤ ⊥⟩
instance instInhabited : Inhabited (SubsystemClass Ω) := ⟨1⟩

theorem one_def : (1 : SubsystemClass Ω) = subsystemClassMk ⊤ ⊤ ⊥ := rfl
theorem zero_def : (0 : SubsystemClass Ω) = subsystemClassMk ⊥ ⊤ ⊥ := rfl

theorem _root_.RankTwoForms.subsystemClassMk_mul (c : On S C) (n : On S N) (a : On S A) (c' : On Sᶜ C') (n' : On Sᶜ N') (a' : On Sᶜ A') :
    subsystemClassMk C N A * subsystemClassMk C' N' A' = subsystemClassMk (C ⊓ C') (N ⊓ N') (A ⊔ A') := by
  change mul _ _ = _
  unfold mul
  exact ((exists_mul _ _).choose_spec.choose_spec S _ _ _ _ _ _ c n a c' n' a' rfl rfl).1

theorem _root_.RankTwoForms.subsystemClassMk_add (c : On S C) (n : On S N) (a : On S A) (c' : On Sᶜ C') (n' : On Sᶜ N') (a' : On Sᶜ A') :
    subsystemClassMk C N A + subsystemClassMk C' N' A' = subsystemClassMk (C ⊓ N' ⊔ N ⊓ C') (N ⊓ N') (A ⊔ A') := by
  change add _ _ = _
  unfold add
  exact ((exists_mul _ _).choose_spec.choose_spec S _ _ _ _ _ _ c n a c' n' a' rfl rfl).2

instance : Preorder (SubsystemClass Ω) where
  le X Y := ∃ C C' N A, C ≤ C' ∧ subsystemClassMk C N A = X ∧ subsystemClassMk C' N A = Y
  le_refl X := ⟨_, _, _, _, le_rfl, X.subsystemClassMk_part, X.subsystemClassMk_part⟩
  le_trans := by
    rintro _ _ _ ⟨C, C', N, A, l, rfl, rfl⟩ ⟨D, D', M, B, l', e, rfl⟩
    obtain ⟨g, rfl, rfl, rfl⟩ := subsystem_eq_iff.1 e.symm
    exact ⟨perm g C, D', _, _, le_trans (by simpa) l', subsystemClassMk_perm .., rfl⟩

@[gcongr] theorem _root_.RankTwoForms.subsystemClassMk_le (l : C ≤ C') : subsystemClassMk C N A ≤ subsystemClassMk C' N A := ⟨_, _, _, _, l, rfl, rfl⟩

def sub : Sys Ω := sys X.part X.kernel

def whole : Sys Ω := sys X.source X.kernel

def share : ℝ := X.sub.rank / X.whole.rank

def full (X : Sys Ω) : SubsystemClass Ω := subsystemClassMk X.source X.source X.kernel

def map (x : PPoint F Ω') (X : SubsystemClass Ω) : SubsystemClass Ω' := subsystemClassMk (x X.part) (x X.source) (x X.kernel)

structure Over (k F : SubField Ω) : Prop where
  part : k X.part
  le : X.part ≤ X.source
  whole : X.whole.Over k F

@[irreducible] def hamming (n r : ℕ) : SubsystemClass Ω :=
  letI g := (exists_copies_three X.part X.source X.kernel).choose
  letI N := (range n).inf fun i => perm (g i) X.source
  subsystemClassMk (N ⊓ atLeast (range n) (fun i => perm (g i) X.part) r) N ((range n).sup fun i => perm (g i) X.kernel)

@[simp] theorem sub_subsystemClassMk (C N A : Ω.Sub Unit) : (subsystemClassMk C N A).sub = sys C A := by
  obtain ⟨g, h⟩ := exists_perm C N A; simp [sub, h]

@[simp] theorem whole_subsystemClassMk (C N A : Ω.Sub Unit) : (subsystemClassMk C N A).whole = sys N A := by
  obtain ⟨g, h⟩ := exists_perm C N A; simp [whole, h]

@[simp] theorem share_subsys (C N A : Ω.Sub Unit) : (subsystemClassMk C N A).share = exc C A / exc N A := by simp [share]

@[simp] theorem full_sys (N A : Ω.Sub Unit) : full (sys N A) = subsystemClassMk N N A := by
  obtain ⟨g, h⟩ := Sys.exists_perm N A; simp [full, h]

theorem map_subsystemClassMk (x : PPoint F Ω') (c : F C) (n : F N) (a : F A) : (subsystemClassMk C N A).map x = subsystemClassMk (x C) (x N) (x A) := by
  obtain ⟨g, p, q, r⟩ := exists_perm C N A
  rw [map, p, q, r, x.map_perm g c, x.map_perm g n, x.map_perm g a, subsystemClassMk_perm]

@[simp] theorem over_subsystemClassMk : (subsystemClassMk C N A).Over k F ↔ k C ∧ C ≤ N ∧ k N ∧ F A ∧ 0 < exc N A := by
  obtain ⟨g, h⟩ := exists_perm C N A
  exact ⟨fun ⟨p, q, r⟩ => by simp_all, fun h => by constructor <;> simp_all⟩

end SubsystemClass
end RankTwoForms
