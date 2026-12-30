import Gln.GaussianModel.RationalPoints.Isotropic.PointPairings
import Gln.GaussianModel.RationalPoints.Isotropic.UltrafilterField
import Gln.GaussianModel.RationalPoints.SharpPoints.ContinuousPoints
import Gln.GaussianModel.RationalPoints.Elliptic.ScalarFields.Defs

noncomputable section
namespace GaussianFoundations.Points.Isotropic
open Filter Topology Point
variable {I ι : Type} [Finite ι] {𝒰 : Ultrafilter I}

variable (𝒰) in
def samples : Filter (ℕ → I) := .ofCountableInter {p | ∃ l : Filter I, l.IsCountablyGenerated ∧ 𝒰 ≤ l ∧ ∀ s, Tendsto s atTop l → s ∈ p}
  (fun F c h => by
    choose l g u k using fun p : F => h p.2
    have := c.to_subtype
    exact ⟨⨅ p, l p, inferInstance, le_iInf u, fun s t p m => k ⟨p, m⟩ s (tendsto_iInf.1 t _)⟩)
  fun _ _ ⟨l, g, u, k⟩ h => ⟨l, g, u, fun s t => h (k s t)⟩

instance : CountableInterFilter (samples 𝒰) := countableInter_ofCountableInter ..

instance : (samples 𝒰).NeBot := forall_mem_nonempty_iff_neBot.1 fun _ ⟨l, _, u, k⟩ =>
  have := 𝒰.neBot.mono u; l.exists_seq_tendsto.imp k

theorem sample {p : I → Prop} (h : ∀ᶠ n in 𝒰, p n) : ∀ᶠ s in samples 𝒰, ∀ᶠ m in hyperfilter ℕ, p (s m) :=
  ⟨𝓟 {n | p n}, inferInstance, le_principal_iff.2 h, fun _ t => Nat.hyperfilter_le_atTop (tendsto_principal.1 t)⟩

theorem sample_pos {p : ℝ → I → Prop} (h : ∀ ε > 0, ∀ᶠ n in 𝒰, p ε n) : ∀ᶠ s in samples 𝒰, ∀ ε > 0, ∀ᶠ m in hyperfilter ℕ, ∃ δ < ε, p δ (s m) :=
  (eventually_countable_forall.2 fun n : ℕ => sample (h (1 / (n + 1)) (by positivity))).mono fun _ k _ e =>
    let ⟨n, l⟩ := exists_nat_one_div_lt e; (k n).mono fun _ k => ⟨_, l, k⟩

theorem sample_tendsto {f : I → ℝ} {a} (h : Tendsto f 𝒰 (𝓝 a)) : ∀ᶠ s in samples 𝒰, Tendsto (f ∘ s) (hyperfilter ℕ) (𝓝 a) :=
  ⟨comap f (𝓝 a), inferInstance, h.le_comap, fun _ t => (tendsto_comap_iff.1 t).mono_left Nat.hyperfilter_le_atTop⟩

variable {L L' L'' : Lin} [World L] [World L'] [World L'']

theorem to_term {Λ : CopyLimit 𝒰 L L'} {X Y} (t : Λ.To X Y) (e : IntTerm ι) : Λ.To (fun n => e.eval (X n)) (e.eval Y) := by
  induction e <;> simp only [IntTerm.eval] <;> first | assumption | exact Λ.to_bot | exact Limit.To.map ‹_› _ | exact Limit.To.comap ‹_› _ | exact Limit.To.inf ‹_› ‹_›

variable {Λ : CopyLimit 𝒰 L L'}

theorem sample_ht (Γ : Limit.Power L L'') {X} {Y : L'.Sub ι} (t : Λ.To X Y) (b : Bdl Y) :
    ∀ᶠ s in samples 𝒰, ∃ Y', Γ.To (fun m => X (s m)) Y' ∧ Bdl Y' ∧ ht Y' = ht Y := by
  have low (q : {q : ℚ // q < ht Y}) := (Λ.ht_le_iff t).not.1 fun h => h.2.not_gt q.2
  push Not at low
  choose δ p low using low
  filter_upwards [sample_pos ((Λ.ht_le_iff t).1 ⟨b, le_rfl⟩), eventually_countable_forall.2 fun q => sample (low q)] with s up low
  replace up ε (p : 0 < ε) : ∀ᶠ m in hyperfilter ℕ, ∃ V, Bdl V ∧ dist V (X (s m)) ≤ ε ∧ ht V / 1 ≤ ht Y + ε :=
    (up ε p).mono fun m ⟨δ, l, V, v, x, y⟩ => ⟨V, v, by linarith, by linarith⟩
  obtain ⟨Y', t'⟩ := Γ.exists_lim fun ε p => ⟨_, up ε p⟩
  obtain ⟨b', l⟩ := (Γ.ht_le_iff t').2 up
  refine ⟨Y', t', b', l.eq_of_not_lt fun l => ?_⟩
  obtain ⟨q, x, y⟩ := exists_rat_btwn l
  obtain ⟨m, ⟨V, v, d, l⟩, k⟩ := (((Γ.ht_le_iff t').1 ⟨b', x.le⟩ _ (p ⟨q, y⟩)).and (low ⟨q, y⟩)).exists
  exact l.not_gt (k V v d)

variable {k : Type} [Field k] [Ground k] [Module k L.M] [Scalars k L] [Module k L'.M] [Scalars k L'] [Module k L''.M] [Scalars k L''] [Λ.KeepsScalars k]

theorem sample_point (Γ : Limit.Power L L'') [Γ.KeepsScalars k] {X} {P : Point k L'} (t : Λ.To X (P line)) (b : Bdl (P line)) :
    ∀ᶠ s in samples 𝒰, ∃ R : Point k L'', Γ.To (fun m => X (s m)) (R line) ∧ Bdl (R line) ∧ R.canonical = P.canonical := by
  have e (r : ℕ) := (formula fun p : M k => line (2 ^ r • p)).to_eval Λ.to_top (A := fun n _ => X n) fun _ => t
  simp only [← P.eq_eval] at e
  filter_upwards [sample_ht Γ t b, eventually_countable_forall.2 fun r => sample_ht Γ (e r) (mem b _),
    eventually_countable_forall.2 fun n => sample_tendsto ((to_term t (lineRule n).lhs).tendsto_excess₂ (to_term t (lineRule n).rhs))] with s ⟨Y, t, b, _⟩ h rule
  obtain ⟨R, rfl⟩ := (exists_point_iff k).2 fun n => ((to_term t _).le_iff (to_term t _)).2 (excess_eq_zero₂.2 (P.holds n) ▸ rule n)
  refine ⟨R, t, b, congrArg (limUnder _) (funext fun r => ?_)⟩
  obtain ⟨Y, u, -, e⟩ := h r
  rw [tateHeightQuotient, tateHeightQuotient, ← e, u.unique (Formula.to_eval _ Γ.to_top fun _ => t), R.eq_eval]

variable [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.C.toClass.HasScalars k]

theorem exists_sample {σ : Type} [Countable σ] (Γ : Flat c L'') [Γ.KeepsScalars k] {P : σ → Point k L'} (m : ∀ j, Λ.K c (P j line)) (p : ∀ j, (P j).Taut)
    {φ : σ → σ → Z → ℂ} (cont : ∀ j l, Continuous (φ j l))
    (h : ∀ j l {z : I → Z} {ζ} (t : Tendsto z 𝒰 (𝓝 ζ)), ((P j).push (Λ.tr c t).toPHom).pairing (P l) = φ j l ζ) :
    ∃ R : σ → Point k L'', (∀ j, (R j).Over Γ.K) ∧ ∀ j l z, (Γ.move z (R j)).pairing (R l) = φ j l z.lim := by
  choose S cS X t a using fun j => Λ.exists_rep (copious_alg c) (m j).1
  choose g d using fun j l => Site.exists_disjoint (cS l) (cS j)
  let F j l a ζ n := (sumFormula k a).eval ⊤ ![c.tr ζ (X j n), perm (g j l) (X l n)]
  let B j l (a : GaussianInt) ζ := 2 * (Z.exp ζ * (P j).naive + ‖(a : ℂ)‖ ^ 2 * (P l).naive + 2 * (a * φ j l ζ).re)
  have cB j l a : Continuous (B j l a) := by fun_prop
  have key j l b r ε (e : 0 < ε) : ∀ᶠ n in 𝒰, ∀ ζ ∈ CompactExhaustion.choice Z r, ∃ V, Bdl V ∧ dist V (F j l b ζ n) ≤ ε ∧ ht V ≤ B j l b ζ + ε := by
    by_contra! n
    obtain ⟨z, n⟩ := n.choice
    obtain ⟨ζ, -, u : Tendsto z 𝒰 _⟩ := (CompactExhaustion.isCompact _ r).ultrafilter_le_nhds' (𝒰.map z) (n.mono fun _ => And.left)
    have D := CopyLimit.dilates (Λ := Λ) (c := c) u
    have t₁ := CopyLimit.to_tr u (t j) (fun n => (a j n).1) (m j).2; have t₂ := Λ.to_perm (g j l) (t l)
    rw [← push_apply _ (m j)] at t₁; rw [← hom_apply] at t₂
    have i := On.indep (Λ.on_of_to t₁ fun n => c.on_tr _ (a j n).2) (Λ.on_of_to t₂ fun n => On.image (a l n).2 _) (d j l)
    have q := Taut.naive_add ⟨D.bundle_push_line (m j) (m j).2, by rw [D.naive (m j) (m j).2, D.canonical (m j) (m j).2, (p j).2]⟩ ((p l).copy (g j l)) i b
    rw [pairing_copy_right (D.bundle_push_line (m j) (m j).2) (m l).2, h, D.naive (m j) (m j).2, naive_copy (m l).2, naive, add_smul_line i] at q
    have := (Λ.ht_le_iff (C := B j l b ζ) ((sumFormula k b).to_eval Λ.to_top (A := fun n => ![_, _]) (B := ![_, _]) (Fin.forall_fin_two.2 ⟨t₁, t₂⟩))).1
      ⟨Formula.mem _ Bdl.top (Fin.forall_fin_two.2 ⟨D.bundle_push_line (m j) (m j).2, bundle_copy_line (m l).2 _⟩), by linarith⟩ _ (half_pos e)
    obtain ⟨n, ⟨V, v, x, y⟩, w, -, k⟩ := (this.and ((((cB j l b).tendsto ζ |>.comp u).eventually_const_le (sub_lt_self _ (half_pos e))).and n)).exists
    exact (k V v (x.trans (by linarith))).not_ge (by dsimp at w; linarith)
  obtain ⟨s, R, up⟩ := ((eventually_countable_forall.2 fun j => sample_point Γ.1 (t j) (m j).2).and
    (eventually_countable_forall.2 fun x : _ × _ × (ℤ × ℤ) × _ => sample_pos (key x.1 x.2.1 ⟨x.2.2.1.1, x.2.2.1.2⟩ x.2.2.2))).exists
  choose R u b e using R
  have o j : (R j).Over Γ.K := over_iff.2 ⟨⟨_, u j, fun _ => (a j _).1⟩, b j⟩
  refine ⟨R, o, fun j l z => ?_⟩
  have t₁ := Γ.to_tr z (u j) fun _ => (a j _).1; have t₂ := Γ.to_perm (g j l) (u l)
  rw [← Γ.move_apply (o j)] at t₁; rw [← hom_apply] at t₂
  have i := On.indep (Γ.on_of_to t₁ fun n => c.on_tr _ (a j _).2) (Γ.on_of_to t₂ fun n => On.image (a l _).2 _) (d j l)
  rw [← pairing_copy_right (Γ.over_move z (o j)).2 (b l) (g j l)]
  refine pairing_of_le (Γ.over_move z (o j)).2 (bundle_copy_line (b l) _) i fun w n => ?_
  rw [(Γ.dilates z).canonical ((o j).1 _) (b j), canonical_copy (b l), e, e, ← (p j).2, ← (p l).2, naive, add_smul_line i, div_le_iff₀' two_pos]
  refine ((Γ.ht_le_iff (C := B j l w z.lim) ((sumFormula k w).to_eval Γ.to_top (A := fun n => ![_, _]) (B := ![_, _])
    (Fin.forall_fin_two.2 ⟨t₁, t₂⟩))).2 fun ε e => ?_).2.trans (by simp only [B, n, one_pow, one_mul, le_rfl])
  obtain ⟨r, m⟩ := (CompactExhaustion.choice Z).exists_mem_nhds z.lim
  filter_upwards [up (j, l, (w.1, w.2), r) _ (half_pos e), z.tendsto m, ((cB j l w).tendsto _ |>.comp z.tendsto).eventually_le_const
    (lt_add_of_pos_right _ (half_pos e))] with n ⟨δ, l, k⟩ m x
  exact (k _ m).imp fun V v => ⟨v.1, v.2.1.trans (by linarith), by have : ht V ≤ B j _ w _ + δ := v.2.2; dsimp at x; linarith⟩

end GaussianFoundations.Points.Isotropic
