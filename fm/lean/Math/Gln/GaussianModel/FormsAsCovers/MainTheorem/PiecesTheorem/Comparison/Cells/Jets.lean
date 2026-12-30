import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Cells.CoarseBaseUnits
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.Subquotient.Main

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent QuaternionForms Grand Filter Powers FormsAsCovers.Near.Diagonal Prime.Yoneda FibreRefinement
open Grand.Limit (Divisors IsConvex units)
open FormsAsCovers.Graph (Meets)
open OpHom (ofFEmb)
open scoped Grand.Volume

variable {P P' P₀ : Type} {d d₀ : ℕ} [Divisors P] [Divisors P'] {X : Summit.Model P d} {X' : Summit.Model P' 2} {Y : X.Over}

theorem Jets.matches_of {Y' : X'.Over} {J : Jets Y'.Ring Y.flat.Fn Y.all} {left Z deg} (near : J.near = nearSec left Z deg) (convex : ∀ v ≥ 0, IsConvex (deg v) ∧ 0 ≤ deg v) {D D'}
    (c : IsConvex D) (h : ∀ θ > (0 : ℝ), ∃ v ≤ θ • 1, ∃ E ≥ D', J.Matches Y'.all (D + deg v) E) : J.Matches Y'.all D D' := fun s m => by
  replace h (θ) (p : (0 : ℝ) < θ) : ∃ v ≤ θ • 1, s ∈ J.ring ∧ J.right s ∈ J.near (D + deg v) := (h θ p).imp fun _ => And.imp_right fun ⟨_, l, k⟩ => k (Y'.sec_le l m)
  rw [near] at h ⊢
  obtain ⟨v, -, ring, -, span⟩ := h 1 one_pos
  refine ⟨ring, mem_wideSec_of_near c fun δ z => ?_, AddSubgroup.closure_mono (Set.image2_subset_right (s := {s | IsLoose (Y₀ := Y) deg (D + deg v) s})
    (s' := {s | IsLoose (Y₀ := Y) deg D s}) fun s ⟨x, a, b, i, m, k⟩ => ⟨x, a, v + b, i, m, by rwa [map_add, ← add_assoc]⟩) span⟩
  obtain ⟨C, C0, le⟩ := (convex 1 zero_le_one).1.isDivisor.exists_le
  obtain ⟨θ, θ0, lt⟩ := exists_pos_mul_lt z C
  obtain ⟨v, l, -, k, -⟩ := h θ θ0
  refine ⟨_, Divisors.add_mem c (convex _ (smul_nonneg θ0.le zero_le_one)).1, fun p => ?_,
    Model.Over.wideSec_mono (add_le_add le_rfl (by simpa only [map_sub, sub_nonneg] using (convex _ (sub_nonneg.2 l)).2)) k⟩
  have := Grand.Limit.majorant_pos p
  rw [map_smul]; dsimp
  grw [le_of_abs_le (le p), ← X.le_weak, ← lt]; linarith

variable {L : Lin} [World L] [Arith L] {F : CoverField L} {𝓣 : F.Two} {G : Set (Op F.lin)} [Meets d₀ P₀] {W : Counted P₀} {H₀ : W.Holds 𝓣} {H : Marked F W} {ρ : Fin 2 → ℚ}
  {B : FormsAsCovers.Near.Diagonal.Base 𝓣 G} {A : W.Atlas} {u v : P₀ → ℝ}

theorem IsAbsorbedUnit.add : IsAbsorbedUnit H B A u → IsAbsorbedUnit H B A v → (∀ s, Fixes B s) → IsAbsorbedUnit H B A (u + v) := by
  rintro ⟨φ, rfl, ⟨m, a⟩, x, h⟩ ⟨ψ, rfl, ⟨n, b⟩, y, k⟩ fixes
  refine ⟨φ + ψ, funext fun _ => map_add .., ⟨m ⊔ n, add_mem (A.mono le_sup_left a) (A.mono le_sup_right b)⟩, x * y, fun i => (h.1 i).mul (k.1 i), fun _ => fixes _, fun _ _ Y => ?_⟩
  have s := h.tendsto m a Y; have t := k.tendsto n b Y
  simpa only [Pi.mul_apply, map_mul, map_add] using! Model.Over.nearby_mul (Divisors.unit_mem (A.model.unit m ⟨φ, a⟩)) (Divisors.unit_mem (A.model.unit n ⟨ψ, b⟩)) s t

variable (H₀) in
def IsOwn (u : P₀ → ℝ) : Prop := ∃ (ψ : W.E) (x : ℕ → Op F.Sq), (W.val · ψ) = u ∧ (∀ i, IsUnit (x i)) ∧ W.monos.Mono ψ (ofFEmb H₀.emb <| x ·)

theorem IsOwn.eventually (h : IsOwn H₀ u) : ∀ᶠ A in W.models, ∀ {G} {B : FormsAsCovers.Near.Diagonal.Base 𝓣 G} {H : Marked F W} {ρ}, H.Scales H₀ ρ → (∀ s, Fixes B s) → IsAbsorbedUnit H B A u := by
  obtain ⟨ψ, x, e, unit, mono⟩ := h
  filter_upwards [W.eventually_mem ψ, eventually_matrices mono] with A mem near G B H ρ scales fixes
  exact ⟨ψ, e, mem.exists, (ofFEmb (F.flows (-.log (ρ 0)) (-.log (ρ 1))) <| x ·), fun i => (unit i).map _, fun _ => fixes _, fun n m Y => (near n m Y).congr fun i =>
    congrArg (Y.embed <| Y.change.hom ·) <| .symm ((scales.hom _).trans (congrArg H₀.hom (Op.graph_inj.1 (by simp))))⟩

theorem isOwn_half (j) (t : ℚ) : IsOwn H₀ (t • (W.val · (H₀.half j))) := by
  obtain ⟨a, k⟩ : ∃ a, 𝓣.isUnits_sq.Agrees (-(t • Pi.single j 1)) a := by have := 𝓣.isUnits_sq.agrees_rep (-(t • Pi.single j 1)); exact ⟨_, this⟩
  refine ⟨_, _, funext fun p => ?_, fun i => ((Group.isUnit (a i)).map (Units.coeHom _)).map Grand.Volume.ofMap, H₀.mono k⟩
  simp only [Source.Holds.half, map_neg, map_rat_smul, Pi.smul_apply, smul_neg]

variable (H₀) in
def powersOfTwoSpan : Submodule ℝ (P₀ → ℝ) := .span ℝ (.range fun j p => W.val p (H₀.half j))

set_option maxHeartbeats 800000 in
theorem eventually_jets_matches [Closed.IsCover F] {N : Submodule ℝ (P₀ → ℝ)} (own : ∀ u ∈ N, IsOwn H₀ u) {𝓤 : Set (P₀ → ℝ)} (count : 𝓤.Countable) (sub : 𝓤 ⊆ ↑(N ⊔ powersOfTwoSpan H₀)) :
    ∀ᶠ A in W.models, ∀ {G} {B : FormsAsCovers.Near.Diagonal.Base 𝓣 G} {H : Marked F W} {ρ}, H.Scales H₀ ρ → (∀ s, Fixes B s) → (∀ u ∈ 𝓤, ∃ v, 0 ≤ u + zerosOf H v) →
    ∀ (h : IsBase H B A) {P P' : Type} [Divisors P] [Divisors P'] {d} {X : Summit.Model P d} {X' : Summit.Model P' 2} {π π'} {f : A.model.Lower X π} {f' : A.model.Lower X' π'}
      {Y} (β : Finer.Beside f f' Y) {U : ConstantCompositum (toFn H f Y)} (Λ : (thin U.change B).Layout) {K K'} (dom : ∀ v, π (poles H v) ∈ Deg K) {dom' : ∀ v, π' (poles H v) ∈ Deg K'}
      (S : Stage (β.finerBaseComparison h Λ dom')) {J : Site ↪ Site}, Disjoint (.range J) (h.baseComparison₂ U Λ dom).reserved → ∃ 𝒥 : Jets β.model.Ring Y.flat.Fn Y.all,
        𝒥.near = nearSec (FibreRefinement.left Y J) (jetRing U.ι S.σ S.R) ((Deg K).subtype ∘ₗ (h.baseComparison₂ U Λ dom).deg) ∧ 𝒥.left = FibreRefinement.left Y J ∧
        (∀ {u s z}, S.σ.HasJets S.R u s z → s ∈ 𝒥.ring ∧ 𝒥.right s = Prime.Yoneda.up U.ι z) ∧
        ∀ u ∈ Submodule.span ℚ 𝓤, ∀ g ≥ 0, 𝒥.Matches β.model.all (π (u + zerosOf H g)) (π' (u + zerosOf H g)) := by
  have := count.to_subtype
  choose e mem t two sum using fun u : 𝓤 => Submodule.mem_sup.1 (sub u.2)
  filter_upwards [eventually_countable_forall.2 fun u : Submodule.span ℚ (.range e) => (own u ((Submodule.span_le (p := N.restrictScalars ℚ)).2 (Set.range_subset_iff.2 mem) u.2)).eventually,
    eventually_countable_forall.2 fun x : Fin 2 × ℚ => (isOwn_half (H₀ := H₀) x.1 x.2).eventually] with A first halves
  intro G B H ρ scales fixes polar h P P' _ _ d X X' π π' f f' Y β U Λ K K' dom dom' S J off
  let V := Submodule.span ℚ (.range e) ⊔ .span ℚ (.range fun j p => W.val p (H₀.half j))
  have held (u) (m : u ∈ V) : IsAbsorbedUnit H B A u := by
    obtain ⟨a, x, _, y, rfl⟩ := Submodule.mem_sup.1 m
    obtain ⟨q, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 y
    rw [Fin.sum_univ_two]; exact (first ⟨a, x⟩ scales fixes).add ((halves (0, q 0) scales fixes).add (halves (1, q 1) scales fixes) fixes) fixes
  have val (j) : (W.val · (H.half j)) = ρ j • (W.val · (H₀.half j)) := funext fun p => by rw [scales.half, map_rat_smul]; rfl
  have half (j) : (W.val · (H.half j)) ∈ V := val j ▸ V.smul_mem _ (Submodule.mem_sup_right (Submodule.subset_span ⟨j, rfl⟩))
  obtain ⟨𝒥, near, left, right, main⟩ := Beside.exists_jets S dom off V held half
  refine ⟨𝒥, near, left, right, fun u m g pos => ?_⟩
  let D : ℝ × ℝ →ₗ[ℝ] P₀ → ℝ := .coprod (.toSpanSingleton ℝ _ (W.val · (H.half 0))) (.toSpanSingleton ℝ _ (W.val · (H.half 1)))
  have whole (v) : D v + zerosOf H v = poles H v := funext fun p => by
    have k (x : ℝ) : max x 0 = x + max (-x) 0 := eq_add_of_sub_eq (max_zero_sub_max_neg_zero_eq_self x)
    simp only [poles, k (W.val p _)]; simp [D, zerosOf]; ring
  have up {v} (p : 0 ≤ v) : 0 ≤ poles H v := le_trans (fun _ => by simp [poles]) (poles_mono H p)
  let E := Submodule.span ℚ {u ∈ V | ∃ v, 0 ≤ u + zerosOf H v}
  have rat {E : Submodule ℚ (P₀ → ℝ)} (k : ∀ j, (W.val · (H.half j)) ∈ E) (p q : ℚ) : D (p, q) ∈ E := add_mem (E.smul_mem p (k 0)) (E.smul_mem q (k 1))
  have close (t : ℝ × ℝ) {θ : ℝ} (z : 0 < θ) : ∃ p q : ℚ, ((p, q) : ℝ × ℝ) - t ∈ Set.Icc 0 (θ • 1) := by
    obtain ⟨⟨p, a⟩, q, b⟩ := And.intro (exists_rat_btwn (lt_add_of_pos_right t.1 z)) (exists_rat_btwn (lt_add_of_pos_right t.2 z))
    exact ⟨p, q, sub_nonneg.2 ⟨a.1.le, b.1.le⟩, sub_le_iff_le_add'.2 ⟨by simpa using a.2.le, by simpa using b.2.le⟩⟩
  have all : Submodule.span ℚ 𝓤 ≤ E ⊔ D.range.restrictScalars ℚ := Submodule.span_le.2 fun u m => by
    have has : ∀ j, (W.val · (H.half j)) ∈ D.range := Fin.forall_fin_two.2 ⟨⟨(1, 0), by simp [D]⟩, (0, 1), by simp [D]⟩
    have le : powersOfTwoSpan H₀ ≤ D.range := Submodule.span_le.2 (Set.range_subset_iff.2 fun j => (Submodule.smul_mem_iff (D.range.restrictScalars ℚ) (scales.pos j).ne').1 (val j ▸ has j))
    obtain ⟨s, es⟩ := le (two ⟨u, m⟩)
    obtain ⟨⟨p, q, l, -⟩, v, k⟩ := And.intro (close s one_pos) (polar u m)
    have eq : e ⟨u, m⟩ + D s = u := es ▸ sum ⟨u, m⟩
    refine Submodule.mem_sup.2 ⟨e ⟨u, m⟩ + D (p, q), Submodule.subset_span ⟨add_mem (Submodule.mem_sup_left (Submodule.subset_span ⟨_, rfl⟩)) (rat half p q), v + (((p : ℝ), (q : ℝ)) - s),
      (add_nonneg k (up l)).trans_eq ?_⟩, _, ⟨s - ((p : ℝ), (q : ℝ)), rfl⟩, ?_⟩ <;> simp only [← whole, map_add, map_sub]
    exacts [by linear_combination -eq, by linear_combination eq]
  obtain ⟨w, mem, _, ⟨s, rfl⟩, rfl⟩ := Submodule.mem_sup.1 (all m)
  have unit (ψ) := (W.mem_units _).2 ⟨ψ, rfl⟩
  have c (j) : IsConvex ((W.val · (-H.half j)) ⊔ 0) := Divisors.sup_mem (Divisors.unit_mem (unit _)) Grand.Limit.IsConvex.zero
  refine Jets.matches_of near (fun _ p => ⟨(h.baseComparison₂ U Λ dom).isConvex p, (h.baseComparison₂ U Λ dom).nonneg p⟩) (f.isPull.convex (Divisors.add_mem (Divisors.unit_mem
    (add_mem ((W.mem_units _).2 ((held w (Submodule.span_le.2 (Set.sep_subset ..) mem)).imp fun _ => And.left)) (add_mem (Submodule.smul_mem _ s.1 (unit _)) (Submodule.smul_mem _ s.2 (unit _)))))
      (Divisors.add_mem (Divisors.smul_mem pos.1 (c 0)) (Divisors.smul_mem pos.2 (c 1))))) fun θ z => ?_
  obtain ⟨p, q, l, small⟩ := close s z
  refine ⟨_, small, _, f'.isPull.monotone (le_add_of_nonneg_right (up l)), ?_⟩
  have := main _ (add_mem mem (rat (E := E) (fun j => Submodule.subset_span (s := {u ∈ V | ∃ v, 0 ≤ u + zerosOf H v}) ⟨half j, axis j 1, (up (by fin_cases j <;> simp [axis, Prod.le_def])).trans_eq
    ((whole (axis j 1)).symm.trans (congrArg (· + _) (by fin_cases j <;> simp [D, axis])))⟩) p q)) _ (add_nonneg pos l)
  rw [show w + D (p, q) + zerosOf H (g + (((p : ℝ), (q : ℝ)) - s)) = w + D s + zerosOf H g + poles H (((p : ℝ), (q : ℝ)) - s) by simp only [← whole, map_add, map_sub]; abel] at this
  exact (congrArg (𝒥.Matches _ · _) (f.isPull.linear.map_add ..)).mp this

end FormsAsCovers.Summit.Fibres.Finer
