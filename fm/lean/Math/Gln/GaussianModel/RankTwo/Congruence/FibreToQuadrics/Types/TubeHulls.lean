import Gln.GaussianModel.RankTwo.Congruence.FibreToQuadrics.Types.ProportionBound
import Gln.GaussianModel.RankTwo.Congruence.FibreToQuadrics.Types.Defs
import Gln.GaussianModel.RankTwo.SecondReduction.TwoPrimes.ProportionsAndHulls
import Gln.GaussianModel.RankTwo.SecondReduction.Jensen.Main

noncomputable section
namespace RankTwoForms.Congruence
open GaussianFoundations GaussianFoundations.Galois Maass Planes Points ValuedField Filter Topology Lattices Leaf Leaf.Column RankTwoForms.Congruence.Rows Descent
open RankTwoForms.Integers (Model DegreeLe)

variable {τ : Scale} {L Ω : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {Y : Coordinate W}
  {Φ : Far W} {𝓜 : Model S Y Φ} {O : Sys Ω} {A : Φ.Pt → Φ.K.Sub Unit} {X : Marked 𝓜.leaf} {𝒰 : Ultrafilter ℝ} {a b Λ θ : ℝ}

theorem degreeLe_pow {i} (o : O.Over S.const ⊤) (h : DegreeLe S O i a) {k : ℕ} (p : 0 < k) : DegreeLe S (O ^ k) i (k * a) := by
  induction k, p using Nat.le_induction with
  | base => simpa using h
  | succ k _ ih =>
    have a0 : 0 ≤ a := (Height.tilt_nonneg _ O le_rfl).trans (h 0 le_rfl)
    refine fun Λ l => ge_of_tendsto (x := atTop) (f := fun t => k * a + a + k * a * a / t)
      (by simpa [add_mul] using (tendsto_id.const_div_atTop (k * a * a)).const_add (k * a + a)) ((eventually_ge_atTop Λ).mono fun t le => ?_)
    have t0 := l.trans le
    have := Height.tilt_nonneg (S.height i) O t0
    grw [Height.tilt_mono _ _ l le, pow_succ, Height.tilt_mul_le _ (o.pow k) o t0, ih t t0, h t t0]

theorem has_pow (h : 𝓜.Has O A X) {k : ℕ} (p : 0 < k) : ∃ B, 𝓜.Has (O ^ k) B (X.pow k) := by
  induction k, p using Nat.le_induction with
  | base => exact ⟨A, by rwa [pow_one, show X.pow 1 = X by simp [Marked.pow, Marked.mul, Marked.fresh]]⟩
  | succ k _ ih => exact ih.elim fun _ k => ⟨_, pow_succ' O _ ▸ 𝓜.mul (Marked.disjoint_fresh _ X.countable) h (𝓜.copy _ _ k)⟩

theorem mean_r (h : 𝓜.Has O A X) (u : (𝒰 : Filter ℝ) ≤ atTop) : (mean 𝒰 fun g => |X.r g - O.rank|) = 0 :=
  le_antisymm (le_of_forall_gt_imp_ge_of_dense fun ε e => by simpa [𝓜.rank h] using (𝓜.share h ⊤ ε e).mean_le u) (Weight.nonneg _ fun _ => abs_nonneg _)

theorem exists_product (h : 𝓜.Has O A X) {α : Type} (p : α → Equiv.Perm Site) (m : α → Member) (off : ∀ a, Disjoint (𝓜.line.sites ∪ X.sites) (p a '' Y.sites))
    (d : Pairwise fun a b => Disjoint (p a '' Y.sites) (p b '' Y.sites)) (s : Finset α) : ∃ O' A' X', 𝓜.Has O' A' X' ∧ X'.sites = X.sites ∪ ⋃ a ∈ s, p a '' Y.sites ∧
      (∀ z, ValuedField.red (A' z) = ValuedField.red (A z) ⊔ s.sup fun a => perm (p a) (ValuedField.red (Φ.value Y.toRules z (m a)))) ∧
      ∀ g z, X'.fn g z = X.fn g z ⊔ s.sup fun a => perm (p a) ((𝓜.member (m a)).fn g z) := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨O, A, X, h, by simp⟩
  | cons a s n ih =>
    obtain ⟨O', A', X', h', dj, e, e'⟩ := ih
    have same := 𝓜.sites_member (m a)
    obtain ⟨q, fix, eq⟩ := Site.exists_glue₂ 𝓜.line.countable Y.countable 1 (p a) (same ▸ (𝓜.member (m a)).disjoint) (by simpa using (off a).mono_left le_sup_left)
    have im : q '' (𝓜.member (m a)).sites = p a '' Y.sites := by rw [same, Set.image_congr eq]
    have k := 𝓜.copy q fix (𝓜.has_member (m a))
    have apart : Disjoint X'.sites (q '' (𝓜.member (m a)).sites) := by
      rw [im, dj]; exact ((off a).mono_left le_sup_right).union_left (Set.disjoint_iUnion₂_left.2 fun b m => d (ne_of_mem_of_not_mem m n))
    refine ⟨_, _, _, 𝓜.mul apart h' k, ?_, fun z => ?_, fun g z => ?_⟩
    · show X'.sites ∪ q '' _ = _
      rw [dj, im]; ext; simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_cons]; grind
    · rw [ValuedField.red.map_sup_of_indep (On.indep (𝓜.on_kernel h' z) (𝓜.on_kernel k z) apart), e, On.congr (X := Φ.value ..) (Φ.on_member ..) eq, Finset.sup_cons]
      simp only [Galois.Point.map_perm]; ac_rfl
    · show X'.fn g z ⊔ perm q ((𝓜.member (m a)).fn g z) = _
      rw [e', On.congr (same ▸ (𝓜.member (m a)).on_fn g z) eq, Finset.sup_cons]; ac_rfl

variable {x : 𝓜.good} {T : Setting (𝓜.reduction x).K 𝓜.leaf} (place : T.V = (𝓜.reduction x).place) (h : 𝓜.Has O A X)
include place h

theorem excMod_le_gauss (link : T.O.Linked) {R} (s : Retraction 𝓜.field.incl R) (apart : Disjoint (𝓜.line.sites ∪ X.sites) R) {J} (j : On Rᶜ J) (p : 0 < θ) :
    (tubes T.𝒰 (T.S.point T.ρ) fun z => excMod θ ((𝓜.reduction x).point.through s J) (T.V.tube X z)) ≤ Φ.gauss fun z => exc J (ValuedField.red (A z)) := by
  obtain ⟨U, u, o⟩ := exists_on J
  obtain ⟨g, fix, d⟩ := exists_perm_disjoint (X.countable.union s.countable) u 𝓜.line.countable (X.disjoint.union_right (apart.mono_left le_sup_left))
  replace o := On.compl (On.image o g) d
  have r := Retraction.off_perm j fun _ m => fix _ (.inr m)
  have := excMod_le_of_jets T X (J := (𝓜.reduction x).point.through s (perm g J)) (σ := Φ.gauss.share (ValuedField.red <| A ·) (perm g J)) link
    ((𝓜.reduction x).point.toPoint.on (s.off (apart.mono_left le_sup_left) r o)) p fun ε e => ((𝓜.reduction x).share_le h ε e).mono fun m k => by
      simpa [place, add_comm] using (k R s (perm g J) apart (by rw [Set.compl_union]; exact On.inter o r)).mean_le T.le
  rw [Integers.share_perm_eq _ _ (fun z => ValuedField.red.on (On.inl (𝓜.on_kernel h z))) fix] at this
  refine (Weight.congr _ fun z => ?_).trans_le this
  rw [← excMod_perm _ _ θ g, On.fixed (On.inl (T.V.on_tube X z)) fix, Maass.PPoint.through_perm _ s j fun _ m => fix _ (.inr m)]

theorem hull_tube (Z) (l : 0 ≤ Λ) :
    (tubes T.𝒰 (T.S.point T.ρ)).hull Λ (T.V.emb (𝓜.down Z)) (T.V.tube X) = Φ.gauss.hull Λ (𝓜.up Z) (ValuedField.red <| A ·) :=
  (Weight.hull_emb _ T.V.emb _ _).trans (𝓜.hull h _ _ T.le (T.generic _) Z Λ l)

theorem hull_tube_mul (Z) (l : 0 ≤ Λ) (s : Multiset Member) :
    (sampledSystem₂ (T.V.emb (𝓜.down Z)) (T.V.tube X) * plain (fun z m => T.V.tube (𝓜.member m) z) s).hull (tubes T.𝒰 (T.S.point T.ρ)) Λ =
      (sampledSystem₂ (𝓜.up Z) (ValuedField.red <| A ·) * plain (fun z m => ValuedField.red (Φ.value Y.toRules z m)) s).hull Φ.gauss Λ := by
  induction s using Multiset.induction generalizing O A X with
  | empty =>
    have : HasLim A := .of_on X.countable (𝓜.on_kernel h)
    simpa [plain, l] using hull_tube place h Z l
  | cons m s ih =>
    obtain ⟨U, c, o⟩ := Site.exists_large (eventually_on Z)
    obtain ⟨q, fix, d⟩ := (𝓜.member m).exists_fresh (c.union X.countable)
    have k := 𝓜.copy q fix (𝓜.has_member m)
    have apart : Disjoint X.sites ((𝓜.member m).copy q fix).sites := d.mono_left le_sup_right
    simp only [plain, Multiset.map_cons, Multiset.prod_cons, ← mul_assoc] at ih ⊢
    convert ih (𝓜.mul apart h k) using 3
    · rw [← T.V.sample_tube_copy (𝓜.member m) q fix ⊤, sampledSystem_mul (On.inl (T.V.emb.on (𝓜.down.on o))) (fun z => On.inr (T.V.on_tube X z)) (N' := perm q ⊤) (by simp)
        fun z => On.compl (T.V.on_tube ((𝓜.member m).copy q fix) z) d]
      simp
    · have : HasLim A := .of_on X.countable (𝓜.on_kernel h)
      have : HasLim (Φ.value Y.toRules · m) := .of_on Y.countable fun _ => Φ.on_member ..
      rw [← sampled_perm q ⊤, sampledSystem_mul (On.inl (𝓜.up.on o)) (fun z => On.inr (ValuedField.red.on (𝓜.on_kernel h z))) (N' := perm q ⊤) (by simp)
        fun z => On.compl (On.image (ValuedField.red.on (𝓜.on_kernel (𝓜.has_member m) z)) q) d]
      simp [ValuedField.red.map_sup_of_indep (On.indep (𝓜.on_kernel h _) (𝓜.on_kernel k _) apart)]

end RankTwoForms.Congruence
