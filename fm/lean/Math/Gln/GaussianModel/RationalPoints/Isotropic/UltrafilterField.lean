import Gln.GaussianModel.RationalPoints.Isotropic.NeutralLimit
import Gln.GaussianModel.RationalPoints.SharpPoints.LimitField
import Gln.GaussianModel.RationalPoints.Curves.ClosedConstants.Ultrapower
import Gln.GaussianModel.RationalPoints.Height.Defs
import Gln.GaussianModel.RationalPoints.Scalars.ExtensionsAndLimits

noncomputable section
namespace GaussianFoundations.Points.Isotropic.CopyLimit
open Filter Topology Galois Nullstellensatz
variable {L L' : Lin} [World L] [World L'] {I ι : Type} [Finite ι] {𝒰 : Ultrafilter I} (Λ : CopyLimit 𝒰 L L') {X : I → L.Sub ι} {Y : L'.Sub ι}
  {P : Class L} {S T : Set Site}

theorem exists_rep_on (p : P.IsCopyClosedClass) (m : Λ.cls (fun _ => P) Y) (o : On S Y) (l : S ⊆ T) (i : (T \ S).Infinite) :
    ∃ X, Λ.To X Y ∧ ∀ n, P (X n) ∧ On T (X n) :=
  let ⟨_, t, a⟩ := m; let ⟨_, t, o⟩ := Λ.exists_move t o l i; ⟨_, t, fun n => ⟨p.perm _ (a n), o n⟩⟩

theorem exists_rep (p : P.IsCopyClosedClass) (m : Λ.cls (fun _ => P) Y) : ∃ (S : Set Site) (_ : S.Countable) (X : _), Λ.To X Y ∧ ∀ n, P (X n) ∧ On S (X n) :=
  let ⟨S, s, o⟩ := exists_on Y; let ⟨F, f, i, d⟩ := Limit.exists_infinite s
  ⟨_, s.union f, Λ.exists_rep_on p m o (by simp) (by simpa [d.sdiff_eq_left])⟩

theorem copious [Unbounded (𝒰 : Filter I)] (p : P.IsCopyClosedClass) : (Λ.cls fun _ => P).IsCopyClosedClass :=
  ⟨Λ.closed_cls _, fun g _ ⟨_, t, a⟩ => ⟨_, Λ.to_perm g t, fun n => p.perm g (a n)⟩⟩

theorem solvesCocycles [Unbounded (𝒰 : Filter I)] {C : Constants L} (s : C.HasSwaps) (h : C.SolvesCocycles) : (Λ.cls fun _ => C.toClass).SolvesCocycles := by
  let F : SubField L := ⟨C.toClass, C.ample.closed, C.ample.perm⟩
  have r : Rich F.lin := .of_image F.incl (show F.incl.range.Rich from F.range_incl.symm ▸ .of_hasSwaps (k := F) C.ample.packing s le_rfl)
  obtain ⟨Ω, _, _, U, _⟩ := exists_fUltra 𝒰 fun _ => F.lin
  suffices ∃ m : SitedFieldEmbedding Ω L', m.range.toClass = Λ.cls fun _ => F.toClass from this.elim fun m e =>
    (congrArg _ e).mp ((solvesCocycles_range (U.rich fun _ => r) m).2 (theorem89Closed _ _ (fun _ => r) Ω U fun _ =>
      (solvesCocycles_range r F.incl).1 (F.range_incl.symm ▸ h)))
  have ex (ι : Type) [Finite ι] (Y : Ω.Sub ι) : ∃ Y', ∀ X, Families.supported _ X → U.lim X = Y → Λ.To (fun i => F.incl (X i)) Y' := by
    obtain ⟨X, s, rfl⟩ := U.surjective Y
    obtain ⟨S, c, o⟩ := id s
    obtain ⟨Y, t⟩ := Λ.exists_lim_of_on c (fun i => F.incl.on (o i))
      (.of_ht_le (C := 0) (.of_forall fun i => by simpa using neutral_iff_le.1 (C.neutral (F.incl_mem (X i)))))
    exact ⟨Y, fun X' s' e => t.congr_dist (by simpa [e] using U.tendsto_dist s' s)⟩
  choose m t using ex
  refine ⟨⟨⟨.mk' (m _) (fun X Y => ?_) (fun f X => ?_) fun f X => ?_, fun X => ?_⟩, fun g X => ?_⟩, le_antisymm ?_ ?_⟩
  iterate 5 obtain ⟨X, s, rfl⟩ := U.surjective X; have k := t _ _ X s rfl; rotate_left
  · rintro ι _ _ ⟨Y, -, rfl⟩
    obtain ⟨X, s, e⟩ := U.surjective Y
    exact ⟨_, t _ _ X s e, fun _ => F.incl_mem _⟩
  · intro ι _ Y y
    obtain ⟨S, c, X, k, f⟩ := Λ.exists_rep C.ample.1 y
    choose X' e using fun i => F.exists_incl (f i).1
    exact ⟨U.lim X', trivial, (t _ _ X' ⟨S, c, fun i => F.incl.on_iff.1 (e i ▸ (f i).2)⟩ rfl).unique (by simpa only [e] using k)⟩
  · obtain ⟨Y, s', rfl⟩ := U.surjective Y
    exact (t _ _ _ (Families.inf _ s s') (U.lim_inf s s')).unique (by simpa using k.inf (t _ _ Y s' rfl))
  · exact (t _ _ _ (Families.map _ s) (U.lim_map f s)).unique (by simpa using k.map f)
  · exact (t _ _ _ (Families.comap _ s) (U.lim_comap f s)).unique (by simpa using k.comap f)
  · exact tendsto_nhds_unique k.tendsto_rk (by simpa using U.tendsto_rk s)
  · exact (t _ _ _ (s.elim fun S s => ⟨_, s.1.image g, fun i => On.image (s.2 i) g⟩) (UltraOn.Termwise.out g s).symm).unique
      (by simp only [SitedFieldEmbedding.map_perm]; exact Λ.to_perm g k)

variable [Sheaves L] [Places L] {Z : Flow} (c : Curve L Z) {z : I → Z} {ζ : Z}

def K : Class L' := (Λ.cls fun _ => c.Alg) ⊓ Bdl

abbrev C : Class L' := Λ.cls fun _ => c.C.toClass

theorem _root_.GaussianFoundations.Points.Isotropic.copious_alg : c.Alg.IsCopyClosedClass := ⟨c.closed_alg, fun _ _ => c.alg_perm.2⟩

theorem K_perm (g) : Λ.K c Y → Λ.K c (perm g Y) := fun ⟨⟨_, t, a⟩, b⟩ => ⟨⟨_, Λ.to_perm g t, by simpa⟩, by simpa⟩

theorem C_le : Λ.C c ≤ (Λ.cls fun _ => c.Alg) ⊓ Neutral := fun _ _ _ ⟨X, t, a⟩ =>
  ⟨⟨X, t, fun n => c.alg_of_const (a n)⟩, Λ.strict_le ⟨X, t, fun n => c.C.neutral (a n)⟩⟩

variable (u : Tendsto z 𝒰 (𝓝 ζ))
include u

theorem exists_translate (y : Λ.K c Y) : ∃ Y', (Bdl Y' ∧ ht Y' ≤ Z.exp ζ * ht Y) ∧
    ∀ {X}, Λ.To X Y → (∀ n, c.Alg (X n)) → Λ.To (fun n => c.tr (z n) (X n)) Y' := by
  obtain ⟨S, s, X, t, a⟩ := Λ.exists_rep (copious_alg c) y.1
  have key ε (p : 0 < ε) : ∀ᶠ n in 𝒰, ∃ V, Bdl V ∧ dist V (c.tr (z n) (X n)) ≤ ε ∧ ht V / 1 ≤ Z.exp ζ * ht Y + ε := by
    obtain ⟨b, pb, eb⟩ : ∃ b > 0, ht Y + 1 = b * ε := ⟨(ht Y + 1) / ε, by have := ht_nonneg y.2; positivity, by field_simp⟩
    have f := Continuous.tendsto' (f := fun δ => ht Y + δ + b * δ) (by fun_prop) 0 (ht Y) (by simp)
    obtain ⟨δ, q, d₁, d₂⟩ := ((f.eventually_le_const (lt_add_one _)).and ((f.const_mul (Z.exp ζ)).eventually_lt_const (lt_add_of_pos_right _ p))).exists_gt
    filter_upwards [(Λ.ht_le_iff t).1 ⟨y.2, le_rfl⟩ δ q, (((Z.continuous_exp.tendsto _).comp u).mul_const _).eventually_le_const d₂] with n ⟨V, v, d, l⟩ e
    obtain ⟨W, m, w, k⟩ := c.approximates (a n).1 v pb.le
    have k : ht W + b * dist W (X n) ≤ ht Y + δ + b * δ := by nlinarith only [k, l, d, pb]
    refine ⟨_, (c.bundle_translate_and_height m w (z n)).1, ?_, ?_⟩
    · rw [PartialRankEmbedding.dist_eq _ m (a n).1]; nlinarith only [k, d₁, eb, pb, ht_nonneg w]
    · rw [div_one, (c.bundle_translate_and_height m w (z n)).2]
      exact (mul_le_mul_of_nonneg_left (k.trans' (le_add_of_nonneg_right (by positivity))) (Real.exp_nonneg _)).trans e
  obtain ⟨Y', t'⟩ := Λ.exists_lim_of_on s (fun n => c.on_tr (z n) (a n).2) fun ε p => ⟨_, key ε p⟩
  exact ⟨Y', (Λ.ht_le_iff t').2 key, fun k b => t'.congr_dist (by simpa [a, b] using k.dist_zero t)⟩

theorem exists_tr : ∃ ψ : PartialRankEmbedding (Λ.K c) L', ∀ {ι : Type} [Finite ι] {Y : L'.Sub ι}, Λ.K c Y → (Bdl (ψ Y) ∧ ht (ψ Y) ≤ Z.exp ζ * ht Y) ∧
    ∀ {X}, Λ.To X Y → (∀ n, c.Alg (X n)) → Λ.To (fun n => c.tr (z n) (X n)) (ψ Y) := by
  choose! ψ b s using fun (ι : Type) (_ : Finite ι) (Y : L'.Sub ι) => Λ.exists_translate c u (Y := Y)
  refine ⟨⟨⟨fun Y => ψ _ Y, fun y y' => ?_, fun f _ y => ?_, fun f _ y => ?_⟩, fun y => ?_⟩, fun y => ⟨b _ _ _ y, s _ _ _ y⟩⟩ <;>
    obtain ⟨X, t, p⟩ := y.1 <;> have k := s _ _ _ y t p
  · obtain ⟨X', t', p'⟩ := y'.1
    exact (s _ _ _ (Class.inf _ y y') (t.inf t') fun n => c.Alg.inf (p n) (p' n)).unique (by simpa [p, p'] using k.inf (s _ _ _ y' t' p'))
  · exact (s _ _ _ (Class.map _ y) (t.map f) fun n => c.Alg.map (p n)).unique (by simpa [p] using k.map f)
  · exact (s _ _ _ (Class.comap _ y) (t.comap f) fun n => c.Alg.comap (p n)).unique (by simpa [p] using k.comap f)
  · exact tendsto_nhds_unique k.tendsto_rk (by simpa using t.tendsto_rk)

def tr : PartialRankEmbedding (Λ.K c) L' := (Λ.exists_tr c u).choose

variable {Λ c}

theorem to_tr (t : Λ.To X Y) (a : ∀ n, c.Alg (X n)) (b : Bdl Y) : Λ.To (fun n => c.tr (z n) (X n)) (Λ.tr c u Y) :=
  ((Λ.exists_tr c u).choose_spec ⟨⟨X, t, a⟩, b⟩).2 t a

theorem K_tr (y : Λ.K c Y) : Λ.K c (Λ.tr c u Y) := ⟨y.1.elim fun _ t => ⟨_, to_tr u t.1 t.2 y.2, by simp [t.2]⟩, ((Λ.exists_tr c u).choose_spec y).1.1⟩

theorem ht_tr (y : Λ.K c Y) : ht (Λ.tr c u Y) = Z.exp ζ * ht Y := by
  obtain ⟨X, t, a⟩ := y.1
  have e : Λ.tr c u.inv (Λ.tr c u Y) = Y := (to_tr u.inv (to_tr u t a y.2) (by simpa) (K_tr u y).2).unique (by simpa)
  have : ht (Λ.tr c u.inv _) ≤ _ := ((Λ.exists_tr c u.inv).choose_spec (K_tr u y)).1.2
  exact le_antisymm (a := ht (Λ.tr c u Y)) ((Λ.exists_tr c u).choose_spec y).1.2 ((le_inv_mul_iff₀ (Z.exp_pos ζ)).1 (by simpa [e] using this))

theorem tr_perm (g) (y : Λ.K c Y) : Λ.tr c u (perm g Y) = perm g (Λ.tr c u Y) :=
  y.1.elim fun _ t => (to_tr u (Λ.to_perm g t.1) (by simp [t.2]) (by simp [y.2])).unique (by simpa using Λ.to_perm g (to_tr u t.1 t.2 y.2))

theorem on_tr (y : Λ.K c Y) : On S Y → On S (Λ.tr c u Y) := fun ⟨T, l, t, e⟩ => ⟨T, l, t, fun g f => by rw [← tr_perm u g y, e g f]⟩

theorem dilates : ScalesHeights (Λ.tr c u).toPHom (Z.exp ζ) := ⟨fun g => Λ.K_perm c g, fun g => tr_perm u g, fun y _ => (K_tr u y).2, fun y _ => ht_tr u y⟩

variable {k : Type} [Field k] [Module k L.M] [Scalars k L] [Module k L'.M] [Scalars k L'] [Λ.KeepsScalars k] [c.C.toClass.HasScalars k]

instance : (Λ.K c).HasScalars k := ⟨fun a => ⟨Class.scalar _ a, Class.scalar _ a⟩⟩

instance : (Λ.tr c u).KeepsScalars k :=
  ⟨fun a => ⟨Class.scalar _ a, (to_tr u (Λ.to_scalar a) (fun _ => c.Alg.scalar a) (Bdl.scalar a)).unique (by simpa [c.C.toClass.scalar a] using Λ.to_scalar a)⟩⟩

end GaussianFoundations.Points.Isotropic.CopyLimit
