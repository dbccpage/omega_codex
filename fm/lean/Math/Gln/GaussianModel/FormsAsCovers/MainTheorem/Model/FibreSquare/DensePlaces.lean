import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.FibreSquare.MatchedPairs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.FibreSquare.Closure
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.TotalSpace.CoverSquare

noncomputable section
namespace FormsAsCovers.Summit.Square
open Grand Grand.Limit Grand.Place FormsAsCovers.Graph Filter Topology NumberField GaussianTensorProducts.Product.Transfer FormsAsCovers.Period
open Over (Wide extra)
open GaussianFoundations (Lin World)

section
variable {P E ι : Type} [AddCommGroup E] {a m d : ℕ} {Z : Numbers E a} {φ ψ : ℕ → E} {A B : Set (Val E)}

theorem Separable.exists_seq [Nonempty ι] (h : Separable φ A) (f : ι → E) : ∃ χ : ℕ → ι, ∀ G ∈ A, (∀ k, G (f (χ k)) = 0) → ∀ i, G (f i) = 0 := by
  obtain ⟨C, sub, count, all⟩ := h.exists_countable_inequalities (T := .range fun i (G : Val E) => |G (f i)|) (Set.forall_mem_range.2 fun _ => by fun_prop) 0
  choose! g e using fun D (m : D ∈ C) => Set.mem_range.1 (sub m)
  obtain ⟨χ, le⟩ := Set.countable_iff_exists_subset_range.1 (count.image g)
  refine ⟨χ, fun G m z i => abs_nonpos_iff.1 (all G m (fun D c => ?_) _ ⟨i, rfl⟩)⟩
  obtain ⟨k, eq⟩ := le ⟨D, c, rfl⟩
  rw [← e D c, ← eq]; simp [z]

variable (φ A) in
structure Rules : Prop where
  separable : Separable φ A
  bound (ψ : E) : ∃ M ≥ 0, ∀ G ∈ A, |G ψ| ≤ M * total φ G

theorem Rules.square (h : Rules φ A) {Φ : ℕ → Fin 2 → E} {S} (l : ∀ G ∈ S, (∀ i, G.comp (side i) ∈ A) ∧ ∑ i, total φ (G.comp (side i)) ≤ total Φ G) : Rules Φ S := by
  have key {G ψ M} (m : G ∈ S) (z : 0 ≤ M) (k : ∀ i, |G.comp (side i) (ψ i)| ≤ M * total φ (G.comp (side i))) : |G ψ| ≤ M * total Φ G := by
    grw [← Finset.univ_sum_single ψ, map_sum, Finset.abs_sum_le_sum_abs, ← (l G m).2, Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => k i
  obtain ⟨s, count, near⟩ := h.1
  refine ⟨⟨_, Set.countable_pi fun _ : Fin 2 => count, fun ψ ε p => ?_⟩, fun ψ => ?_⟩
  · choose χ i k using fun i => near (ψ i) ε p
    exact ⟨χ, i, fun G m => map_sub G χ ψ ▸ key m p.le fun i => by rw [Pi.sub_apply, map_sub]; exact k i _ ((l G m).1 i)⟩
  choose M z k using fun i => h.bound (ψ i)
  have o := Fintype.sum_nonneg (f := M) z
  exact ⟨_, o, fun G m => key m o fun i => (k i _ ((l G m).1 i)).trans (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun i _ => z i) (by simp)) (total_nonneg ..))⟩

theorem isNegligible [Meets d P] {val : P → Val E} (mem : ∀ u, u ∈ Limit.units P ↔ ∃ φ, (val · φ) = u) (c : Computes Z val) (dim : d = m + 1) {S} (h : S ∈ almost P) :
    IsNegligible Z m (val '' Sᶜ) := by
  rintro _ ⟨A, p, -, rfl⟩
  have poly := (isPoly_iff mem).2 ⟨A, p, rfl⟩
  obtain ⟨⟨F, div, pos, mono, le, top⟩, κ, eq, num⟩ := And.intro (h _ fun _ => poly) (exists_chow mem c)
  have n := (Made.pow poly d).nef
  rw [Fin.prod_const] at le
  obtain ⟨C, steady⟩ := isSteady ((cl fun p => A (val p)) ^ d)
  choose D t near using fun k : ℕ => exists_near mem (ε := (1 / 2) ^ k) (by positivity) ((div (k + 1)).sub (div k))
  replace near (k p) : |(D k)⁺ (val p) - (F (k + 1) p - F k p)| ≤ (1 / 2) ^ k * weak p := by
    have := near k p; have : F k p ≤ F (k + 1) p := mono k.le_succ p; rw [Pi.posPart_apply, posPart_def]; grind
  have b (k) := isDivisor_toric mem (t k).posPart
  refine ⟨_, fun k => (t k).posPart, fun _ => posPart_nonneg _, ?_, ?_⟩
  · simp only [← num, map_mul, map_pow, eq (t _).posPart, eq p.toric, ← dim]
    refine ((summable_of_sum_range_le (c := 1) (fun k => sub_nonneg.2 (n.mono (div k) (div (k + 1)) (mono k.le_succ))) fun k => ?_).add
      (summable_geometric_two.mul_right C)).of_nonneg_of_le (fun k => n.nonneg (b k) fun _ => posPart_nonneg _) fun k => ?_
    · rw [Finset.sum_range_sub fun k => deg (cl (F k) * _)]; linarith [le k, n.nonneg (div 0) (pos 0)]
    simpa only [LinearMap.comp_apply, cl_sub, map_sub, sub_le_iff_le_add'] using! le_of_abs_le (steady (by positivity) ((b k).sub ((div _).sub (div k))) (near k))
  rintro _ ⟨p, m, rfl⟩ s
  obtain ⟨k, l⟩ := ((top p m).eventually_gt_atTop (F 0 p + ∑' k, ((D k)⁺ (val p) + (1 / 2) ^ k * weak p))).exists
  have := weak_pos p
  have := (Finset.sum_le_sum fun k _ => by linarith [(abs_le.1 (near k p)).1] : ∑ j ∈ .range k, (F (j + 1) p - F j p) ≤ ∑ j ∈ .range k, ((D j)⁺ (val p) + (1 / 2) ^ j * weak p)).trans
    ((s.add (summable_geometric_two.mul_right _)).sum_le_tsum _ fun _ _ => add_nonneg (posPart_nonneg _) (by positivity))
  linarith [Finset.sum_range_sub (F · p) k]

end

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)] {𝓖 : Grand.Setting L n}
  {𝓗 : Grand.Setting L (base n)} {S : Total.Surface L n} (T : Total 𝓖 𝓗 S)

def _root_.FormsAsCovers.Summit.Total.under (p : T.P) : Chain (base n) × (ℕ → ℝ) := ((T.place p).1.det, (T.place p).2)

def LiesOver (G : Val (Wide n)) (r : Chain (base n) × (ℕ → ℝ)) : Prop := r.1.IsFixed ∧ ∀ χ, G (basic n χ) = r.1.val χ.1 + extra r.2 χ.2

def allowed : Set (Pair n) := T.pairs

theorem exists_series : ∃ φ, Major T.count.numbers (2 * frank n - 1) φ ∧ letI A := {G ∈ Over.val '' {q | q.1 ∈ allowed T} | Converges φ G}
    Rules φ A ∧ IsNegligible T.count.numbers (2 * frank n - 2) {G ∈ A | G ≠ 0 ∧ ∀ r ∈ T.base, ¬LiesOver G r} ∧
    (∀ p, Converges φ (Over.val (T.place p)) → weak p ≤ total φ (Over.val (T.place p))) ∧
    ∀ G ∈ candidates (allowed T), Converges φ G → G ≠ 0 → ∀ r ∈ T.base, LiesOver G r → ∃ p, Over.val (T.place p) = G ∧ T.under p = r := by
  obtain ⟨P, _, x, c, full⟩ := T.full
  obtain ⟨⟨φ₀, j₀, le₀, all₀⟩, φ₁, j₁, le₁, all₁⟩ := And.intro c.major T.places.major
  obtain ⟨φ, major, h⟩ := Major.exists_add ⟨_, j₀⟩ ⟨_, j₁⟩
  have place {G} : G ∈ Over.val '' {q | q.1 ∈ allowed T} ∧ Converges φ G → G = 0 ∨ ∃ p, Over.val (x p) = G ∧ majorant p ≤ total φ G := by
    rintro ⟨⟨q, m, rfl⟩, k⟩
    refine (em _).imp_right fun z => ?_
    obtain ⟨p, rfl⟩ := all₀ q m z (h k).1
    exact ⟨p, rfl, (Graph.le_weak p).trans ((le₀ p _ (Summable.hasSum (h k).1)).trans ((le_add_of_nonneg_right (total_nonneg ..)).trans_eq (h k).2.2))⟩
  have small {ψ M} (z : 0 ≤ M) (l : ∀ p, |Over.val (x p) ψ| ≤ M * majorant p) (G) (m) : |G ψ| ≤ M * total φ G :=
    (place (G := G) m).elim (by simp +contextual [total]) fun ⟨p, e, k⟩ => (e ▸ l p).trans (by gcongr)
  refine ⟨φ, major, ⟨?_, fun ψ => (IsDivisor.of_unit ((c.mem_units _).2 ⟨ψ, rfl⟩)).exists_le.imp fun _ k => ⟨k.1.le, small k.1.le k.2⟩⟩, fun A fr => ?_,
    fun p k => (le₁ p _ (Summable.hasSum (h k).2.1)).trans ((le_add_of_nonneg_left (total_nonneg ..)).trans_eq (h k).2.2), ?_⟩
  · let _ : ∀ b : Bool, HasField (bif b then n else base n) := Bool.rec (baseField n) ‹HasField n›
    refine (Total.separable c.mem_units (n := fun b : Bool => bif b then n else base n) (c := Bool.rec (x · |>.1.det) (x · |>.1.chain)) (Bool.rec c.dets c.chains)
      (Set.countable_range fun i p => (x p).2 i) (Set.range_subset_iff.2 fun i => (c.mem_units _).2 ⟨(0, .single i 1), by simp [Over.val, extra]⟩) fun u m => ?_).imp
      fun s => .imp_right fun k ψ ε p => (k ψ ε p).imp fun χ => .imp_right fun l => by simpa only [map_sub] using! small (ψ := χ - ψ) p.le (by simpa only [map_sub])
    obtain ⟨φ, rfl⟩ := (c.mem_units _).1 m
    refine add_mem (b := fun p => extra (x p).2 φ.2)
      (add_mem (Submodule.subset_span (.inr (Set.mem_iUnion.2 ⟨true, φ.1.1, rfl⟩))) (Submodule.subset_span (.inr (Set.mem_iUnion.2 ⟨false, φ.1.2, rfl⟩))))
      (Submodule.span_mono Set.subset_union_left (Finsupp.mem_span_range_iff_exists_finsupp.2 ⟨φ.2, funext fun p => ?_⟩))
    simp [extra, Finsupp.linearCombination_apply, Finsupp.sum]
  · obtain ⟨F, t, o, s, k⟩ := isNegligible (m := 2 * frank n - 2) c.mem_units c.computes (by have := T.rank; omega) full A fr
    refine ⟨F, t, o, s, fun G ⟨m, z, bad⟩ => ?_⟩
    obtain ⟨p, rfl, -⟩ := (place m).resolve_left z
    exact k _ ⟨p, (bad _ · ⟨(x p).1.det_fixed, val_basic _⟩), rfl⟩
  rintro _ ⟨⟨q, y⟩, ⟨round, ok⟩, rfl⟩ k z ⟨r, y'⟩ m ⟨fixed, e⟩
  obtain rfl : y = y' := funext fun i => by simpa [extra] using e (0, .single i 1)
  obtain ⟨q', a, rfl, same⟩ := exists_det q fixed (AddMonoidHom.ext fun χ => by simpa using (e (χ, 0)).symm)
  replace ok := ok q' (a ▸ round) same
  rw [show Over.val (q, y) = Over.val (q', y) from congrArg (AddMonoidHom.coprod · (extra y)) same.symm] at k z ⊢
  obtain ⟨p, e⟩ := all₁ (q', y) ⟨⟨m, ok⟩, ok.1.1.1.1⟩ z (h k).2.1
  exact ⟨p, congrArg _ e, by rw [Total.under, e]⟩

variable (full : T.IsFull) (keeps : T.Keeps (allowed T))
include keeps

theorem dense : (∀ ψ, Major (numbers full) (2 * frank n - 1 + (2 * frank n - 2)) ψ → LivesOn (numbers full) {G ∈ matched (allowed T) | Converges ψ G ∧ ∀ D, IsToric D →
      (∀ x : Twin T.under, letI G := paired (Over.val <| T.place ·) x; Converges ψ G → D G ≤ total ψ G) → D G ≤ total ψ G}) ∧
    ∃ W : Dense (2 * frank n - 1 + (2 * frank n - 2)) T.under (Over.val <| T.place ·) T.count.numbers (numbers full), W.S ⊆ matched (allowed T) ∧ Separable W.φ W.S := by
  obtain ⟨φ, major, rules, small, le, place⟩ := exists_series T
  have h := isProduct_square full
  have m0 : 0 < 2 * frank n - 2 := by have := T.rank; omega
  have lift (i) := (transfers_side full i).major (h.covers i).big Joined.two_mul_frank major
  obtain ⟨Φ, j, sum⟩ := (lift 0).exists_add (lift 1)
  have mem {G} (m : G ∈ matched (allowed T)) (c : Converges Φ G) : (∀ i, G.comp (side i) ∈ Over.val '' {q | q.1 ∈ allowed T} ∧ Converges φ (G.comp (side i))) ∧
      ∑ i, total φ (G.comp (side i)) ≤ total Φ G :=
    ⟨fun i => ⟨Set.image_mono (fun q k => k.2 q.1 k.1 rfl) (m i).1, by fin_cases i; exacts [(sum c).1, (sum c).2.1]⟩, ((Fin.sum_univ_two _).trans (sum c).2.2).le⟩
  have linear {G} (m : G ∈ matched (allowed T)) (c : ℝ) (ψ) : G (c • ψ) = c * G ψ := by
    rw [← Finset.univ_sum_single ψ, Finset.smul_sum, map_sum, map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => let ⟨q, _, e⟩ := (m i).1; by rw [← Pi.single_smul]; exact (e ▸ Over.val_smul q c (ψ i) :)
  have big : ∃ A, IsFree A ∧ 0 < top (numbers full) A := by
    obtain ⟨⟨R, r, c, p, l⟩, A, fr, q⟩ := And.intro (h.leads 0) (h.covers 0).big
    obtain ⟨t, k⟩ := ((l fr).eventually_const_lt (mul_pos p q)).exists
    exact ⟨_, ((fr.map _).nat t).add r, pos_of_mul_pos_left k (by positivity)⟩
  refine (and_iff_left_of_imp fun key => ?_).2 fun ψ k => ?_
  · have r := rules.square (Φ := Φ) (S := {G ∈ matched (allowed T) | Converges Φ G}) fun _ m => mem m.1 m.2
    refine ⟨⟨⟨rfl, big, _, Φ, j, (linear ·.1), fun ψ => (r.bound ψ).imp fun _ k G m => k.2 G ⟨m.1, m.2.1⟩, key Φ j⟩, T.places.mem_units, fun _ => Over.val_smul _,
      T.places.computes, fun m t l => m.2.2 _ t fun x c => (l x).trans ?_⟩, fun _ => And.left,
      r.1.imp fun _ => .imp_right fun k ψ ε p => (k ψ ε p).imp fun _ => .imp_right fun l G m => l G ⟨m.1, m.2.1⟩⟩
    have this (i) := le (Twin.π i x)
    simp only [← paired_side (val := (Over.val <| T.place ·))] at this
    exact (Fin.sum_univ_two _).trans_le ((add_le_add (this 0 (sum c).1) (this 1 (sum c).2.1)).trans_eq (sum c).2.2)
  obtain ⟨ψ', k', -, near⟩ := k.exists_weaker
  obtain ⟨ψ₂, k₂, old⟩ := k.exists_add k'
  obtain ⟨Ψ, k₃, sum₃⟩ := j.exists_add k₂
  have r := rules.square (Φ := Ψ) (S := {G ∈ matched (allowed T) | Converges Ψ G}) fun _ m =>
    (mem m.1 (sum₃ m.2).1).imp_right fun l => l.trans ((le_add_of_nonneg_right (total_nonneg ..)).trans_eq (sum₃ m.2).2.2)
  let W : Spread (numbers full) _ := ⟨rfl, big, _, Ψ, k₃, (linear ·.1), fun ψ => (r.bound ψ).imp fun _ => And.right, k₃.livesOn rfl (livesOn_matched full keeps)⟩
  replace mem (p : W.Place) := (mem p.mem.1 (sum₃ p.mem.2).1).1
  have sum₂ (p : W.Place) := old (sum₃ p.mem.2).2.1
  have convex : IsConvex fun p : W.Place => total ψ p.val := Divisors.limit_mem fun ε e => let ⟨N, l⟩ := (near ε e).exists
    ⟨_, W.convex (isPolytope_partialSum ψ N), fun p => (abs_sub_comm ..).trans_le ((l _ (sum₂ p).2.1).trans (mul_le_mul_of_nonneg_left (a := ε) (c := total Ψ p.val)
      (by linarith [(sum₂ p).2.2, (sum₃ p.mem.2).2.2, total_nonneg ψ p.val, total_nonneg Φ p.val]) e.le))⟩
  obtain ⟨⟨χ, sees⟩, ξ, all⟩ := And.intro (rules.1.exists_seq (basic n)) (rules.1.exists_seq id)
  obtain ⟨_, ⟨⟨q, hq, rfl⟩, c⟩, z⟩ := h.exists_horizontal m0 (major.livesOn Joined.two_mul_frank (T.places.lives (.of_forall T.places.mem))) χ
  replace z := sees _ ⟨⟨q, hq.1.2, rfl⟩, c⟩ z
  obtain ⟨C, sub, count, tests⟩ := r.1.exists_countable_inequalities (T := {D | IsToric D ∧ ∀ x : Twin T.under, letI G := paired (Over.val <| T.place ·) x; Converges ψ G → D G ≤ total ψ G})
    (fun _ => And.left) (total ψ)
  refine (W.livesOn (S := {G | ∀ D ∈ C, D G - total ψ G ≤ 0}) ((eventually_countable_ball count).2 fun D m => ?_)).mono
    fun G ⟨m, l⟩ => ⟨m.1, (old (sum₃ m.2).2.1).1, fun D a b => tests G m (fun D i => sub_nonpos.1 (l D i)) D ⟨a, b⟩⟩
  refine h.almost_nonpos W ((W.divisor (sub m).1).sub convex.isDivisor) m0 small (χ := (basic n <| χ ·)) (fun _ p i => (p.mem.1 i).2 _)
    ⟨ξ, fun p i ne => not_forall.1 fun z => ne (AddMonoidHom.ext (all _ (mem p i) z))⟩ fun p pos ne => ?_
  have bad (i r) (b : r ∈ T.base) : ¬LiesOver (p.val.comp (side i)) r := fun l => by
    choose x e same using fun j => place _ (p.mem.1 j).1 (mem p j).2 (ne j) r b ⟨l.1, fun χ => (((p.mem.1 j).2 χ).trans ((p.mem.1 i).2 χ).symm).trans (l.2 χ)⟩
    have := (sub m).2 ⟨x, (same 0).trans (same 1).symm⟩
    rw [AddMonoidHom.functions_ext' _ (paired _ _) p.val fun j => (paired_side _ j).trans (e j)] at this
    exact (this (sum₂ p).1).not_gt (sub_pos.1 pos)
  exact ⟨fun i => ⟨mem p i, ne i, bad i⟩, not_forall.1 fun o => bad 0 _ hq.1.1 ⟨q.1.det_fixed, fun χ => (sees _ (mem p 0) o χ).trans ((z χ).symm.trans (val_basic ..))⟩⟩

end FormsAsCovers.Summit.Square
