import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Modules.DirectImage
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Statement
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.Modules.HilbertPolynomial

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Link

open CategoryTheory GaussianFoundations QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology RamanujanBound Ram Tests.Filtration Covers Set
open GaussianFoundations.Laurent hiding reach
open Summit.Model Summit.Model.Over
open Summit.Transport (ground cost)
open Transport.Frame (rowsOf)

variable {P P' : Type} [Divisors P] [Divisors P'] {d d' : ℕ} {X : Summit.Model P d} {X' : Summit.Model P' d'} {H : (convex P).Convex}

theorem IsExactPlainThick.mono {Y : X.Over} {M : Y.Mod H} {p K K' ω 𝒵} (h : IsExactPlainThick M p K ω 𝒵) (c : Cvx p) (l : K' ≤ K) : IsExactPlainThick M p K' ω 𝒵 :=
  ⟨⟨h.space, fun a b x y i => h.exact a b x y (i.mono c l)⟩, fun i => h.field (i.mono c l), fun i => h.thin (i.mono c l), fun z i j => h.kills z (i.mono c l) (j.mono c l)⟩

def Decide₂ (𝓕 : ℝ → Filter X.F) (p g q Z : Deg H) (𝒵 : Set (P → ℝ)) (τ : Transport.Test H) (δ θ α : ℝ) (ω : ℝ → ℝ) (S : Set X.F) (s : ℝ := 1) : Prop :=
  ∀ ⦃Y : X.Over⦄ ⦃E : Bool → Y.Cx H⦄ ⦃R⦄ ⦃sites taken : Site ↪ Site⦄, Disjoint (range sites) (range taken) →
  (∀ j, Transport.IsFine 𝒵 ((13 * (d + 4 + margin d + (d + 1)) : ℝ) • p) (E j) ∧ (d + 1) * (cost d (d + 4) * Transport.size p (E j)) ≤ s ∧
    ∀ θ ∈ Ioc 0 1, cost d (d + 4) * ((1 + cost d 1) * Transport.thinAt p θ (E j) + θ * Transport.size p (E j)) ≤ ω θ) →
  (∀ a ∈ [g, g + q], Tied (M := (rowsOf <| E ·)) R p Z (fun e => (𝓕 e).map (ground Y <| move sites ·)) (Icc 0 1) δ a) →
  (∀ f ∈ S, ∀ b ∈ Icc (0 : ℝ) 1, Respects p R θ δ (g + b • Z) (g + q + b • Z) (move taken f)) → |τ (E true).obj.chi - τ (E false).obj.chi| ≤ α

set_option maxHeartbeats 500000 in
theorem exists_decide₂ [NeZero d] [NeZero d'] (le : d ≤ d') {pull} (f : X.Hom X' pull) {𝓣 : Finset ℚ} {U O V} (unit : ∀ t ∈ 𝓣, (t : ℝ) ∈ Icc 0 1)
    (poly : ∀ t ∈ 𝓣, IsPoly X' ((t : ℝ) • pull U + O) ∧ IsPoly X' (V - ((t : ℝ) • pull U + O))) :
    ∃ C > (0 : ℝ), ∃ (κ : Type) (_ : Finite κ) (φ : 𝓣 → 𝓣 → κ → X'.F), (∀ t t' k, φ t t' k ∈ monomials X' (V - (t'.1 - t.1 : ℝ) • pull U) ∩ words X') ∧
    ∀ ⦃H H'⦄ (dom : pull H.1 ∈ Deg H') ⦃J 𝓕 𝒵 τ δ θ α ω σ⦄ ⦃p Q Z : Deg H⦄ ⦃p' g q o : Deg H'⦄ ⦃t : J → 𝓣 × 𝓣⦄ ⦃s : J → X.F⦄, letI π := f.isPull.deg dom
      Decide 𝓕 p Q Z 𝒵 τ (C * δ) θ α (modulus d ω 1) 𝓣 (fun k => ((t k).1, (t k).2)) s σ → σ ≤ 1 → Q.1 = U ∧ o.1 = O ∧ q.1 = V → LinearIndependent ℝ ![π Q, π Z] →
      0 ≤ δ ∧ θ ∈ Ioc 0 1 ∧ 10 * ω θ ≤ δ ∧ Tendsto ω (𝓝[>] 0) (𝓝 0) ∧ (∀ z ∈ 𝒵, 0 ≤ z) → Transport.IsAmple (X.self.all.rich H) p ∧ Cvx Q ∧ Cvx Z ∧ Cvx (p - Q - Z) →
      Transport.IsAmple (X'.self.all.rich H') p' ∧ Cvx (p' - (2 * (d + 1) : ℝ) • π p) ∧ Cvx q ∧ Cvx (p' - q) ∧ In 1 p' o ∧ In 1 p' g →
      Decide₂ (fun e => (𝓕 e).map f.change.hom) p' g q (π Z) (pull '' 𝒵) (τ ∘ₗ .funLeft ℝ ℝ (π · + (g + o))) δ θ α ω
        (range (fun k : 𝓣 × κ => φ k.1 k.1 k.2) ∪ range fun k : J × κ => φ (t k.1).1 (t k.1).2 k.2 * f.change.hom (s k.1)) σ := by
  obtain ⟨m, m0, φ, mem, key⟩ := exists_between (X := X') fun t : 𝓣 => poly t t.2
  refine ⟨6 * m ^ 2, by positivity, _, inferInstance, φ, fun t t' k => by convert mem t t' k using 3; module, ?_⟩
  rintro H H' dom J 𝓕 𝒵 τ δ θ α ω σ p Q Z p' g q o t s D σ1 ⟨rfl, rfl, rfl⟩ free ⟨δ0, θ0, small, lim, pos⟩ ⟨am, cQ, cZ, rest⟩ ⟨am', lp, cq, lq, io, ig⟩ ⟨𝕂, F', c'⟩ E R sites taken apart fits tied letters
  let Y : X'.Over := ⟨𝕂, F', c'⟩
  simp only [List.forall_mem_cons] at tied
  have up {a} (c : Cvx a) : Cvx (f.isPull.deg dom a) := f.isPull.convex c
  have cp : Cvx p := am.nef; have cp' : Cvx p' := am'.nef
  have d0 : (0 : ℝ) ≤ d' := d'.cast_nonneg
  have over' : Cvx (p' - f.isPull.deg dom p) := (lp.add ((up cp).smul (2 * d + 1).cast_nonneg)).congr
  have base {b : ℝ} (m : b ∈ Icc 0 1) : In 2 p' (g + b • f.isPull.deg dom Z) := (ig.add (In.of (K := 1) ((up cZ).smul m.1)
    (((over'.add (up rest)).add (up cQ)).add ((up cZ).smul (sub_nonneg.2 m.2)) |>.congr (by rw [map_sub, map_sub]; module)))).mono cp' (by norm_num)
  have mid {a} (x : Cvx a) (y : Cvx (q - a)) (b : ℝ) (m : b ∈ Icc 0 1) : In 3 p' (g + a + b • f.isPull.deg dom Z) :=
    (((base m).add (In.of (K := 1) x (lq.add y).congr)).mono cp' (by norm_num)).congr
  have low (t : 𝓣) (b : ℝ) (m : b ∈ Icc 0 1) : In 1 p ((t.1 : ℝ) • Q + b • Z) :=
    .of ((cQ.smul (unit t t.2).1).add (cZ.smul m.1)) ((rest.add (cQ.smul (sub_nonneg.2 (unit t t.2).2))).add (cZ.smul (sub_nonneg.2 m.2))).congr
  have first := add_zero g ▸ mid .zero cq.congr
  have fix (t t' k) : move taken (φ t t' k) = φ t t' k := let ⟨g, e⟩ := Variety.exists_move_on taken (countable_singleton (φ t t' k)); (e _ rfl).trans ((mem ..).1.1 g)
  replace am' : Transport.IsAmple ((Summit.Model.Over.mk 𝕂 F' c').all.rich H') p' := am'
  have this j := exists_isExactPlainThick (K := d' + 4) (ω := ω) (fits j).1 (by linarith only [d0]) am' (fits j).2.2
  choose N w null fair len using this
  replace letters x m b k := Obeys.along (u := w) (fun j a _ => null j a) cp' (letters x m b k) θ0.2 (first b k)
  obtain ⟨S, tied, obeys⟩ := key (M := N) (u := fun t => (t.1 : ℝ) • f.isPull.deg dom Q + o) ⟨true⟩ (fun j => ((fair j).mono cp' (by linarith only)).toIsKoszul) rfl
    (fun t => rfl) (fun _ => base) cp' lq θ0.1.le δ0 (fun x y e => by
      have := LinearIndependent.pair_iff.1 free (x.1.1 - y.1.1) (x.2 - y.2) (by linear_combination (norm := module) e)
      exact Prod.ext (Subtype.ext (Rat.cast_injective (sub_eq_zero.1 this.1))) (sub_eq_zero.1 this.2))
    (tied.1.along (u := w) (fun j a _ => null j a) cp' first) (tied.2.1.along (u := w) (fun j a _ => null j a) cp' (mid cq Cvx.zero.congr))
    fun t b m k => by rw [mul_one, ← fix]; exact letters _ (.inl ⟨(t, k), rfl⟩) b m
  have inner {a} (i : In 1 p' a) : In (d' + 4) p' (a + (g + o)) := (i.add (ig.add io)).mono cp' (by linarith only [d0])
  have size j : ∑ n ∈ .range (d + 1), dim (N j) (f.isPull.deg dom (n • p) + (g + o)) ≤ σ := by
    refine (Finset.sum_le_card_nsmul _ _ _ fun n k => (len j _ (inner (.of (up (cp.smul n.cast_nonneg).congr) ?_))).2).trans (le_trans ?_ (fits j).2.1)
    · rw [map_nsmul]; exact ((lp.add ((up cp).smul (d + 2).cast_nonneg)).add ((up cp).smul (sub_nonneg.2 (Nat.cast_le.2 (Finset.mem_range_succ_iff.1 k))))).congr
    rw [Finset.card_range, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (mod_cast Nat.succ_le_succ le) (mul_nonneg (Transport.cost_twist_constant_pos ..).le (Transport.size_nonneg ..))
  have short j : IsExactPlainThick (N j) p' (1 + (1 + 1)) ω (pull '' 𝒵) := (fair j).mono cp' (by linarith only [d0])
  obtain ⟨F₀, _, _, _, c, ⟨e⟩⟩ : ∃ (F : Type) (_ : OpField F) (_ : Consts 𝕂 F) (_ : HasPoints 𝕂 F) (c : Change X.k X.F 𝕂 F), Nonempty (f.Extends c c') :=
    ⟨_, _, (f.under Y).consts, (f.under Y).points, _, ⟨f.same Y⟩⟩
  replace am : Transport.IsAmple ((Summit.Model.Over.mk 𝕂 F₀ c).all.rich H) p := am
  have this j := IsExactPlainThick.exists_push e dom (M := N j) (short j) le pos am lp (ig.add io) lim σ1 (size j)
  choose F W u v good same using this
  have chi j : (F j).obj.chi = fun a => (E j).obj.chi (f.isPull.deg dom a + (g + o)) :=
    congrArg DFunLike.coe (Transport.polyFun_ext_range (p := Grand.GradedComplexes.hilbert (F j)) (q := .mk (fun a => Grand.GradedComplexes.hilbert (E j) (f.isPull.deg dom a + (g + o))) fun b =>
      ((Grand.GradedComplexes.hilbert (E j)).exists_iterate (f.isPull.deg dom b)).imp fun n z => funext fun a => by
        simpa only [fwdDiff_iter_eq_sum_shift, map_add, map_nsmul, Pi.zero_apply, add_right_comm _ (g + o)] using congrFun z (f.isPull.deg dom a + (g + o))) am fun a i =>
      (same j a (In.mono (K := 1) (by rwa [In, one_smul]) cp (by simp))).2.2.trans (len j _ ((In.add (K := 1) (a := f.isPull.deg dom a)
        ⟨(over'.add (up (a := p + a) i.1)).congr (by rw [map_add]; module), (over'.add (up (a := p - a) i.2)).congr (by rw [map_sub]; module)⟩ (ig.add io)).mono cp' (by linarith only [d0]))).1)
  have test j : (τ ∘ₗ .funLeft ℝ ℝ (f.isPull.deg dom · + (g + o))) (E j).obj.chi = τ (F j).obj.chi := congrArg τ (chi j).symm
  refine (congrArg₂ (fun x y : ℝ => |x - y|) (test true) (test false)).trans_le ?_
  replace D := @D ⟨𝕂, F₀, c⟩ F (fun a => ((pushedRel e dom (g + o) (M := N) S a).comap (along u a)).map (along v a)) sites taken apart good
  refine D (alike_of_tied ?_) fun k b m => ?_
  · rintro _ ⟨t, i, rfl⟩
    refine Tied.along (u := v) (K := 1) (R := fun a => (pushedRel e dom (g + o) (M := N) S a).comap (along u a)) (fun j a i => (same j a i).2.1) cp ?_ (low ⟨t, i⟩)
    apply Tied.comap (u := u) (K := 1) (R := pushedRel e dom (g + o) (M := N) S) (fun j a i => (same j a i).1) cp _ (low ⟨t, i⟩)
    refine Tied.pushed (e := e) (dom := dom) (o := g + o) (M := N) (R := S) (p := p) (Z := Z) (a := (t : ℝ) • Q)
      (𝓕' := fun e => ((𝓕 e).map f.change.hom).map (ground Y <| move sites ·)) ?_ over' fun b _ => le_of_eq ?_
    · rw [map_smul, add_left_comm]
      exact ⟨fun b k j => ((tied ⟨t, i⟩).1 b k j).trans (by gcongr; norm_num), (tied ⟨t, i⟩).2⟩
    simp only [Filter.map_map]
    exact congrArg (Filter.map · _) (funext fun x => (pullFn_ground ..).trans (congrArg (ground Y) (map_move sites f.change.hom (map_smul _) x)))
  rw [Link.respects_iff]
  refine Obeys.along (u := v) (K := 1) (R := fun a => (pushedRel e dom (g + o) (M := N) S a).comap (along u a))
    (fun j a i => (same j a i).2.1) cp (Obeys.comap (u := u) (R := pushedRel e dom (g + o) (M := N) S)
      (Obeys.pushed (e := e) (dom := dom) (o := g + o) (M := N) (R := S) (p := p) ?_ over' θ0.1.le)) θ0.2 (low (t k).1 b m)
  have firm {a} (x : In 3 p' a) : IsFirm (total N) p' θ δ a := fun _ c l σ s r =>
    (isFirm_total (fun j => (fair j).mono cp' (by linarith only [d0])) cp' θ0 x c l σ s r).trans (ENNReal.ofReal_le_ofReal small)
  have row (t : ℝ) : f.isPull.deg dom (t • Q + b • Z) + (g + o) = g + (t • f.isPull.deg dom Q + o) + b • f.isPull.deg dom Z := by rw [map_add, map_smul, map_smul]; abel
  rw [row, row]
  refine obeys (t k).1 (t k).2 _ b m (fun i => ?_) (firm (first b m)) (firm (mid (a := ((t k).1.1 : ℝ) • f.isPull.deg dom Q + o) (poly _ (t k).1.2).1.isConvex (poly _ (t k).1.2).2.isConvex b m))
  have := letters _ (.inr ⟨(k, i), rfl⟩) b m
  beta_reduce at this
  rw [show ∀ x y : X'.F, move taken (x * y) = move taken x * move taken y from map_mul (moveHom taken), fix, map_mul, ← map_move taken f.change.hom (map_smul _)] at this
  exact (pullFn_ground e _).symm ▸ this

end FormsAsCovers.Summit.Robustness.Link
