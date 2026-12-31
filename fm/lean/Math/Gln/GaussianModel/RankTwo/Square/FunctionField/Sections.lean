import Gln.GaussianModel.RankTwo.Square.FunctionField.PolynomialRank
import Gln.GaussianModel.RankTwo.Square.FunctionField.RationalFunctions

noncomputable section
namespace RankTwoForms.Square
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places Lin.Sub Filter Topology

variable {L : Lin} [World L] [Sheaves L] [Places L] {ι κ : Type} [Finite ι] [Finite κ] {Θ : Integers.Theta L} (Q : Square Θ)
  {P : SubField L} {A B : Posn → L.Sub ι} {X : L.Sub ι} {ε : ℝ}

def wide : Filter Q.Factor where
  sets := {p | ∃ (w : ℝ) (S : Set Site), S.Countable ∧ ∀ F : Q.Factor, w ≤ F.width → Disjoint S F.sites → F ∈ p}
  univ_sets := ⟨0, ∅, by simp⟩
  sets_of_superset := fun ⟨w, S, c, h⟩ l => ⟨w, S, c, fun F a b => l (h F a b)⟩
  inter_sets := fun ⟨w, S, c, h⟩ ⟨w', S', c', h'⟩ => ⟨max w w', _, c.union c', fun F a b =>
    ⟨h F (le_of_max_le_left a) (Set.disjoint_union_left.1 b).1, h' F (le_of_max_le_right a) (Set.disjoint_union_left.1 b).2⟩⟩

instance : Q.wide.NeBot := forall_mem_nonempty_iff_neBot.1 fun _ ⟨w, _, c, h⟩ => (Q.exists_factor c w).imp fun F k => h F k.1 k.2

theorem wide_le (w : ℝ) : ∀ᶠ F in Q.wide, w ≤ F.width := ⟨w, ∅, by simp⟩

theorem wide_off (h : ∃ S : Set Site, S.Countable ∧ ∀ t, On S (A t)) : ∀ᶠ F in Q.wide, ∀ t, On F.sitesᶜ (A t) :=
  let ⟨S, c, o⟩ := h; ⟨0, S, c, fun _ _ d t => On.compl (o t) d.symm⟩

structure HasSections (P : SubField L) (A : Posn → L.Sub ι) : Prop where
  sites : ∃ S : Set Site, S.Countable ∧ ∀ t, On S (A t)
  out : ∀ ε > 0, ∀ᶠ F in Q.wide, ∃ U, P U ∧ (∀ᶠ t in cocompact Posn, rk (A t) ≤ rk U + ε) ∧ F.Follows ε U A

variable {Q}

namespace HasSections

theorem const (x : P X) : Q.HasSections P fun _ => X :=
  ⟨by simpa using exists_on X, fun ε e => .of_forall fun F => ⟨X, x, .of_forall fun _ => by linarith, F.follows_const X e.le⟩⟩

theorem inf (a : Q.HasSections P A) (b : Q.HasSections P B) : Q.HasSections P fun t => A t ⊓ B t := by
  refine ⟨let ⟨_, c, o⟩ := a.sites; let ⟨_, c', o'⟩ := b.sites; ⟨_, c.union c', fun t => Class.inf _ (On.inl (o t)) (On.inr (o' t))⟩, fun ε e => ?_⟩
  have p : 0 < ε / 5 := by positivity
  filter_upwards [a.out _ p, b.out _ p, Q.wide_off a.sites, Q.wide_off b.sites] with F ⟨U, m, r, u⟩ ⟨V, n, s, v⟩ o o'
  refine ⟨U ⊓ V, Class.inf _ m n, ?_, (u.inf o v o').weaken (by linarith)⟩
  filter_upwards [r, s, (u.sup v).eventually_rk_le (fun t => Class.sup _ (o t) (o' t)) p] with t r s l
  linarith [rk_sup_add_inf U V, rk_sup_add_inf (A t) (B t)]

theorem map (a : Q.HasSections P A) (f : Mat ι κ) : Q.HasSections P fun t => (A t).map f := by
  refine ⟨let ⟨S, c, o⟩ := a.sites; ⟨S, c, fun t => Class.map _ (o t)⟩, fun ε e => ?_⟩
  have p : 0 < ε / 3 := by positivity
  filter_upwards [a.out _ p, Q.wide_off a.sites] with F ⟨U, m, r, u⟩ o
  refine ⟨U.map f, Class.map _ m, ?_, (u.map f).weaken (by linarith)⟩
  filter_upwards [r, (u.inf o (F.follows_const (Lin.Sub.ker f) le_rfl) fun _ => by in_class).eventually_rk_le (fun t => by in_class) p] with t r l
  linarith [rk_exact f U, rk_exact f (A t)]

theorem comap (a : Q.HasSections P A) (f : Mat κ ι) : Q.HasSections P fun t => (A t).comap f := by
  refine ⟨let ⟨S, c, o⟩ := a.sites; ⟨S, c, fun t => Class.comap _ (o t)⟩, fun ε e => ?_⟩
  have p : 0 < ε / 3 := by positivity
  filter_upwards [a.out _ p, Q.wide_off a.sites] with F ⟨U, m, r, u⟩ o
  refine ⟨U.comap f, Class.comap _ m, ?_, (u.comap o f).weaken (by linarith)⟩
  filter_upwards [r, ((F.follows_const (Lin.Sub.map f ⊤) le_rfl).sup u).eventually_rk_le (fun t => by in_class) p] with t r l
  simp only [rk_comap, exc]; linarith

protected theorem perm (a : Q.HasSections P A) (g : Equiv.Perm Site) : Q.HasSections P fun t => perm g (A t) := by
  refine ⟨let ⟨_, c, o⟩ := a.sites; ⟨_, c.image g, fun t => On.image (o t) g⟩, fun ε e => ?_⟩
  obtain ⟨w, S, c, h⟩ := a.out ε e
  refine ⟨w, _, c.image g, fun F l d => ?_⟩
  obtain ⟨U, m, r, u⟩ := h (F.copy g⁻¹) (by simpa) (by rw [← Set.disjoint_image_iff g.injective]; simpa [Set.image_image] using d)
  refine ⟨perm g U, P.perm_mem g m, by simpa using r, ?_⟩
  simpa only [Factor.Follows, ← F.jets_copy g⁻¹ (perm g U), perm_inv_perm] using u

theorem of_near (s : ∃ S : Set Site, S.Countable ∧ ∀ t, On S (A t))
    (h : ∀ ε > 0, ∃ B, Q.HasSections P B ∧ ∀ᶠ t in cocompact Posn, dist (A t) (B t) ≤ ε) : Q.HasSections P A := by
  refine ⟨s, fun ε e => ?_⟩
  obtain ⟨B, b, d⟩ := h _ (half_pos e)
  filter_upwards [b.out _ (half_pos e), Q.wide_off s, Q.wide_off b.sites] with F ⟨U, m, r, u⟩ o o'
  refine ⟨U, m, ?_, add_halves ε ▸ u.of_eventually_exc_le o' o (d.mono fun t d => (excess_le_dist₂ ..).trans (by rwa [dist_comm]))⟩
  filter_upwards [r, d] with t r d
  linarith [(abs_le.1 (abs_rk_sub_le (A t) (B t))).2]

theorem of_alg {X : L.Sub Unit} (l : Θ.field ≤ P) (a : Q.curve.Alg X) (b : Bdl X) : Q.HasSections P fun t => Θ.tr t X := by
  have s := (IsRat.tr (P := P) (Q.mem_of_alg a)).sites
  refine ⟨s, fun ε e => ?_⟩
  filter_upwards [Q.wide_off s, Q.wide_le (ht X / ε)] with F o w
  replace o : On F.sitesᶜ X := Θ.tr_zero (Q.mem_of_alg a) ▸ o 0
  refine ⟨_, l (Θ.neutral_mem (F.raw.neutral_Γ X)), .of_forall fun t => le_of_mul_le_mul_left ?_ F.width_pos, F.follows_Γ a o e⟩
  have r : F.width * _ = h0 ⊥ X F.width := F.raw.rk_Γ X ⟨Q.curve.reg_of_alg a, o⟩
  rw [(Θ.tr t).rk_eq (Q.mem_of_alg a)]
  linarith [Rules.le_h0_bot b le_rfl F.width, (div_le_iff₀ e).1 w]

theorem tr (l : Θ.field ≤ P) (x : Θ.field X) : Q.HasSections P fun t => Θ.tr t X := by
  let k : SubField L :=
    { Mem X := Θ.field X ∧ Q.HasSections P fun t => Θ.tr t X
      top := ⟨Class.top _, by simpa using const (Class.top _)⟩
      inf := fun ⟨x, a⟩ ⟨y, b⟩ => ⟨Class.inf _ x y, by simpa only [PHom.map_inf _ x y] using a.inf b⟩
      map := fun ⟨x, a⟩ => ⟨Class.map _ x, by simpa only [PHom.map_map _ _ x] using a.map _⟩
      comap := fun ⟨x, a⟩ => ⟨Class.comap _ x, by simpa only [PHom.map_comap _ _ x] using a.comap _⟩
      perm_mem g _ := fun ⟨x, a⟩ => ⟨Θ.field.perm_mem g x, by simpa only [PartialFieldEmb.map_perm _ g x] using a.perm g⟩
      closed ι _ := isClosed_of_closure_subset fun X m => by
        have x : Θ.field X := (Θ.field.closed ι).closure_subset (closure_mono (fun _ h => h.1) m)
        refine ⟨x, of_near (IsRat.tr (P := P) x).sites fun ε e => ?_⟩
        obtain ⟨Y, y, d⟩ := Metric.mem_closure_iff.1 m ε e
        exact ⟨_, y.2, .of_forall fun t => ((Θ.tr t).dist_eq x y.1).trans_le d.le⟩ }
  refine ((fieldOf_le (F := k)).2 ⟨fun _ _ X n => ⟨Θ.neutral_mem n, ?_⟩, fun s => ⟨fieldOf_self _ s, ?_⟩⟩ x).2
  · simpa only [Θ.tr_neutral _ n] using const (l (Θ.neutral_mem n))
  · have e : Q.curve.A (posFlow.of s) = Θ.A s := Q.code _
    exact e ▸ of_alg l (Q.curve.alg_code _) (Q.curve.bdl _)

theorem of_rat (l : Θ.field ≤ P) (a : IsRat Θ P A) : Q.HasSections P A := by
  obtain ⟨_, _, X, Y, f, x, y, h⟩ := a
  exact funext h ▸ ((const x).inf (tr l y)).map f

theorem tendsto_rk (a : Q.HasSections P A) : Tendsto (fun t => rk (A t)) (cocompact Posn) (𝓝 (grk A)) := by
  obtain ⟨r, h⟩ : ∃ r, Tendsto (fun t => rk (A t)) (cocompact Posn) (𝓝 r) := by
    refine cauchy_map_iff_exists_tendsto.1 (Metric.cauchy_iff.2 ⟨inferInstance, fun ε e => ?_⟩)
    have p : 0 < ε / 4 := by positivity
    obtain ⟨F, ⟨U, -, r, u⟩, o⟩ := ((a.out _ p).and (Q.wide_off a.sites)).exists
    refine ⟨{r | r ≤ rk U + ε / 4 ∧ rk U ≤ r + ε / 4 + ε / 4}, r.and (u.eventually_rk_le o p), fun x ⟨_, _⟩ y ⟨_, _⟩ => abs_lt.2 ?_⟩
    constructor <;> linarith
  rwa [grk, (h.mono_left Posn.atTop_le_cocompact).limUnder_eq]

theorem isFn (a : Q.HasSections P A) : Q.IsFn P A := by
  refine ⟨a.sites, fun ε e => ?_⟩
  have p : 0 < ε / 4 := by positivity
  obtain ⟨F, ⟨U, m, r, u⟩, o⟩ := ((a.out _ p).and (Q.wide_off a.sites)).exists
  obtain ⟨φ, u, f, q, l⟩ := (Eventually.and u ((F.fills U p).and ((eventually_thin one_pos).and (eventually_mass_le F.width_pos)))).exists
  refine ⟨F, φ, U, m, q.toProfile, q.pos, l, o, ?_⟩
  filter_upwards [r, u, f] with t r u f
  rw [F.jets_swap U, F.jets_off_bot (q.toProfile.shift t) (by simpa using q.pos) (by simpa) (o t)]
  linarith

end HasSections

omit [Sheaves L] [Places L] in
theorem dist_inf_copies {S T : Set Site} {g : ℕ → Equiv.Perm Site} (c : Copies S T g) {K : L.Sub Unit} (x : On S X) (k : On T K) (U : L.Sub ι) (n : ℕ) :
    dist X ((Finset.range n).inf fun i => perm (g i) U) ≤ Nat.card ι * rk K ^ n + n * dist (X ⊔ K.pow ι) U := by
  have h (n : ℕ) : ∃ R : L.Sub Unit, On Sᶜ R ∧ (∀ i ≥ n, On (g i '' T)ᶜ R) ∧ rk R = rk K ^ n ∧
      dist (X ⊔ R.pow ι) ((Finset.range n).inf fun i => perm (g i) U) ≤ n * dist (X ⊔ K.pow ι) U := by
    induction n with
    | zero => exact ⟨⊤, by simp⟩
    | succ n ih =>
      obtain ⟨R, o, f, r, d⟩ := ih
      have o' : On Sᶜ (perm (g n) K) := On.compl (On.image k _) (c.shared n)
      refine ⟨R ⊓ perm (g n) K, by in_class, fun i l => Class.inf _ (f i (by omega)) (On.compl (On.image k _) (c.pairwise (by omega))), ?_, ?_⟩
      · rw [(On.indep_compl (On.image k _) (f n le_rfl)).symm.rk_inf, r, pow_succ, Emb.rk_eq]
      have e : X ⊔ (R ⊓ perm (g n) K).pow ι = (X ⊔ (perm (g n) K).pow ι) ⊓ (X ⊔ R.pow ι) := by
        refine eq_of_le_of_rk_le (by rw [pow_inf]; exact le_inf (sup_le_sup_left inf_le_right _) (sup_le_sup_left inf_le_left _)) ?_
        have s := rk_sup_add_inf (X ⊔ (perm (g n) K).pow ι) (X ⊔ R.pow ι)
        have t := rk_sup_add_inf R (perm (g n) K)
        have r {Y : L.Sub Unit} (y : On Sᶜ Y) := rk_sup_pow (On.indep_compl x y)
        rw [← sup_sup_distrib_left, ← pow_sup, r o, r o', r (Class.sup _ o' o), sup_comm _ R] at s
        rw [r (Class.inf _ o o')]
        nlinarith [congr(rk X * $t), congr((Nat.card ι : ℝ) * $t)]
      have d' := (perm (g n)).dist_eq (X ⊔ K.pow ι) U
      rw [Hom.map_sup, Lax.map_pow, On.fixed x (c.fix n)] at d'
      rw [e, Finset.range_add_one, Finset.inf_insert]; push_cast
      exact (dist_inf_inf ..).trans (by linarith)
  obtain ⟨R, -, -, r, d⟩ := h n
  refine (dist_triangle _ _ _).trans (add_le_add ?_ d)
  rw [dist_of_le le_sup_left, ← r, ← rk_pow]
  linarith [rk_sup_le X (R.pow ι)]

theorem IsFn.exists_rat (a : Q.IsFn P A) (e : 0 < ε) : ∃ R, IsRat Θ P R ∧ ∀ᶠ t in cocompact Posn, dist (A t) (R t) ≤ ε := by
  obtain ⟨η, h, small⟩ := exists_pos_mul_lt (half_pos e) (Nat.card ι)
  obtain ⟨δ, d, small'⟩ := exists_pos_mul_lt (half_pos e) (η⁻¹ + 1)
  obtain ⟨F, φ, U, u, p, m, l, o, near⟩ := a.near δ d
  obtain ⟨S, cS, o'⟩ := a.sites
  obtain ⟨g, c, -⟩ := exists_copies ℕ (S := S ∩ F.sitesᶜ) (cS.mono Set.inter_subset_left) F.countable cS (disjoint_compl_left.mono_left inf_le_right)
  have r : IsRat Θ P fun t => U ⊔ (F.K (shift t φ)).pow ι := by
    simpa only [PHom.map_pow _ (F.K_mem φ), F.tr_K p] using (IsRat.const u).sup (.tr (Class.pow _ (F.K_mem φ)))
  have w := F.width_pos
  obtain ⟨q, hq⟩ : ∃ q, q = mass φ / F.width := ⟨_, rfl⟩
  have q₀ : 0 < q := by rw [hq]; positivity
  have q₁ : q ≤ 1 := hq ▸ (div_le_one w).2 l
  obtain ⟨n, lo, hi⟩ : ∃ n : ℕ, η⁻¹ ≤ n * q ∧ n * q ≤ η⁻¹ + 1 := ⟨⌈η⁻¹ / q⌉₊, (div_le_iff₀ q₀).1 (Nat.le_ceil _), by
    nlinarith [Nat.ceil_lt_add_one (a := η⁻¹ / q) (by positivity), div_mul_cancel₀ η⁻¹ q₀.ne']⟩
  refine ⟨fun t => (Finset.range n).inf fun i => perm (g i) (U ⊔ (F.K (shift t φ)).pow ι), ?_, near.mono fun t j => ?_⟩
  · induction Finset.range n using Finset.induction with
    | empty => exact .const (Class.top _)
    | insert i s _ ih => simpa only [Finset.inf_insert] using (r.perm (g i)).inf ih
  have k : rk (F.K (shift t φ)) = 1 - q := by linarith [mass_shift ▸ F.corank_kernel_eq_mass_div_width (p.shift t) (by simpa)]
  have x : dist (A t ⊔ (F.K (shift t φ)).pow ι) (U ⊔ (F.K (shift t φ)).pow ι) ≤ q * δ := by
    rw [← F.sup_K_jets (U := U), ← F.sup_K_jets (U := A t), Factor.jets, Factor.jets, ← add_div, mass_shift, div_le_iff₀ m] at j
    rw [dist_eq_excess_add_excess, hq, div_mul_eq_mul_div, le_div_iff₀ w]; linarith
  have y : (1 - q) ^ n ≤ η := by
    have b : (1 - q) ^ n * (1 + q) ^ n ≤ 1 := by rw [← mul_pow]; exact pow_le_one₀ (by nlinarith) (by nlinarith)
    refine le_of_mul_le_mul_right (le_trans ?_ (b.trans (mul_inv_cancel₀ h.ne').ge)) (inv_pos.2 h)
    exact mul_le_mul_of_nonneg_left (by linarith [one_add_mul_le_pow (a := q) (by linarith) n]) (pow_nonneg (by linarith) n)
  refine (dist_inf_copies c (On.inter (o' t) (o t)) (F.on_K (shift t φ)) _ n).trans ?_
  grw [k, x, y, ← mul_assoc, hi]
  linarith

theorem IsFn.hasSections (a : Q.IsFn P A) (l : Θ.field ≤ P) : Q.HasSections P A :=
  .of_near a.sites fun _ e => (a.exists_rat e).imp fun _ => And.imp_left (.of_rat l)

theorem IsFn.mono {P' : SubField L} (a : Q.IsFn P A) (l : P ≤ P') : Q.IsFn P' A :=
  ⟨a.sites, fun ε e => let ⟨F, φ, U, u, h⟩ := a.near ε e; ⟨F, φ, U, l u, h⟩⟩

theorem IsFn.tendsto_rk (a : Q.IsFn P A) : Tendsto (fun t => rk (A t)) (cocompact Posn) (𝓝 (grk A)) := ((a.mono le_top).hasSections le_top).tendsto_rk

instance : Q.Functions where
  tendsto_rk := IsFn.tendsto_rk
  fills F U _ := F.fills U
  sections {ι _ P A} l a ε e := by
    obtain ⟨w, T, cT, h⟩ := (a.hasSections l).out ε e
    obtain ⟨S, cS, o⟩ := a.sites
    refine ⟨w, fun F l f => ?_⟩
    obtain ⟨g, fix, d⟩ := exists_copy (S := S ∩ F.sitesᶜ) (cS.mono Set.inter_subset_left) F.countable cT (disjoint_compl_left.mono_left inf_le_right)
    obtain ⟨U, m, r, u⟩ := h (F.copy g) (by simpa) (by simpa)
    refine ⟨perm g⁻¹ U, P.perm_mem _ m, by simpa using le_of_tendsto a.tendsto_rk r, ?_⟩
    simpa only [Factor.Follows, ← F.jets_copy g (perm g⁻¹ U), perm_perm_inv, fun t => On.fixed (On.inter (o t) (f t)) fix] using u

end RankTwoForms.Square
