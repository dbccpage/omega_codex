import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.GeometricRank.RayChoiceExistence
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Norm.ProfileIntegral

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Strong
open Filter RamanujanBound Transport
open Summit.Main (Given Choices)
open Grand.Limit (Divisors majorant)
open Fibres (polars points)
open Robustness (theoryOf)

local notation "Cvx" => Grand.Limit.IsConvex

theorem Twists.stretch {P : Type} [Divisors P] {d} [NeZero d] {X : Summit.Model P d} {Y : X.Over} {H} {D : Generic.Scale ℕ (Y.all.rich H)} {z o : Deg H} {B : P → ℝ} {Φ : Fibres.Formula B}
    {lines : List (P → ℝ)} {l} (k : Twists D z o Φ (points lines) l) (mem : ∀ υ ∈ lines, υ ⊔ 0 ∈ Deg H) (c : ℝ) :
    Twists D z o Φ ((points lines).rename (c • ·)) (c ^ lines.length * l) := fun R _ _ _ => by
  obtain ⟨t, ⟨s, term, sum⟩, eq⟩ := k R
  have same : (theoryOf H R Y).op ((points lines).rename (c • ·)) Period.Local.euler = c ^ lines.length • (theoryOf H R Y).op (points lines) Period.Local.euler := by
    clear * - mem
    induction lines with
    | nil => simp [points]
    | cons υ lines ih =>
      rw [show points (υ :: lines) = .X (υ ⊔ 0) * points lines from List.prod_cons, map_mul, MvPolynomial.rename_X, Tests.Sheaves.op_mul, Tests.Sheaves.op_mul,
        ih (List.forall_mem_cons.1 mem).2, map_smul, List.length_cons, pow_succ, mul_smul]
      exact congrArg _ (funext fun _ => (theoryOf H R Y).thick_top.op_X_smul ((Generic.exists_isTest Y H (points lines)).choose_spec R) trivial
        ((Y.all.cox H).mem_div.2 ⟨⟨_, mem υ (.head _)⟩, rfl⟩) c)
  refine ⟨(c ^ lines.length * t ·), ⟨(c ^ lines.length * s · ·), fun j => ⟨fun _ _ _ e x y z => by linear_combination c ^ lines.length * (term j).1 e x y z, fun x M q on => ?_⟩,
    fun E x y => by rw [tsum_mul_left, ← sum E x y]⟩, fun E => by rw [mul_assoc, ← eq]⟩
  rw [same, map_smul]; exact congrArg _ ((term j).2 x M q on)

variable {G : Given} (C : Choices G) [C.HasGrids]

theorem convex_lines (a i) : ∀ υ ∈ (C.factorParameters a (some i)).lines, Cvx (υ ⊔ 0) ∧ Cvx (C.farPoints i - υ ⊔ 0) := by
  have up {u} (k : Cvx u) : Cvx fun q : C.Top => max (u (C.side i q.1.1)) 0 := convex_fst (convex_fst ((C.lifting_side i).hom.some.isPull.convex (k.max .zero)))
  have first := up (Summit.Robustness.Link.flat_line (P := C.T.P × ℝ)).1; have second := up (convex_fst (Summit.Robustness.Link.flat_line (P := C.T.P)).1)
  exact List.forall_mem_cons.2 ⟨⟨second, first.congr fun _ => (add_sub_cancel_left ..).symm⟩, List.forall_mem_singleton.2 ⟨first, second.congr fun _ => (add_sub_cancel_right ..).symm⟩⟩

theorem vars_lines (a i) : ∃ cv : Cvx (C.farPoints i), ∀ u ∈ (points (C.factorParameters a (some i)).lines).vars, u ∈ Deg ⟨C.farPoints i, cv⟩ := by
  have each := convex_lines C a i
  have cv : Cvx (C.farPoints i) := ((each _ (.head _)).2.add (each _ (.head _)).1).congr fun _ => sub_add_cancel ..
  refine ⟨cv, fun u m => MvPolynomial.mem_supported.1 (list_prod_mem (S := MvPolynomial.supported ℝ (Deg ⟨_, cv⟩ : Set (C.Top → ℝ))) (List.forall_mem_map.2 fun υ m =>
    MvPolynomial.X_mem_supported.2 ⟨1, ?_⟩)) m⟩
  rw [one_smul]; exact ⟨cv.add (each υ m).1, (each υ m).2⟩

omit [C.HasGrids] in
set_option maxHeartbeats 800000 in
theorem eventually_rooted {V i F σ} (R : Generic.PullbackFormula (N := C.N) V (fun p => C.pr (C.place i p)) F σ) {ξ : Tests.Poly C.Top} {A} (vars : ∀ u ∈ ξ.vars, u ∈ Deg A) :
    ∀ᶠ H in polars C.Top, (∃ δ > (0 : ℝ), δ • majorant ≤ H.1) → ∀ ⦃z W : Deg H⦄, z.1 = C.fast ∘ C.place 0 → W.1 = V → ∃ t, IsRooted (X := C.top) R ξ z W t := by
  obtain ⟨H₀, c₀, L, bounded⟩ := R.exists_bounded C.dim
  have family := (Summit.Near.Top.lifting C i).family C.family
  filter_upwards [bounded, eventually_deg c₀, eventually_deg A.2, R.within.comap Deg, eventually_root C.top R ⟨family.chains.2, family.chains.3⟩ (ξ := ξ)]
    with H bounded m₀ mA within root large z W ez eW
  have unit : Cvx z.1 ∧ 0 ≤ z.1 := ez ▸ ⟨(Summit.Near.Top.plus_legs C).1.1, (Summit.Near.Top.plus_legs C).1.2⟩
  have sees (Y) := seesOnly_top C i Y large unit.1 ez.ge
  have all (Y : C.top.Over) : ∃ t L, IsFinite Y L R ξ z W t := by
    obtain ⟨⟨r, one, dom⟩, β, test⟩ := And.intro ((eventually_ge_atTop 1).and ((IsAmple.polar (A := Y.all.rich H)).eventually ⟨_, m₀⟩)).exists (Generic.exists_isTest Y H ξ)
    obtain ⟨t, sums, bounded, natural⟩ := bounded Y eW unit.1 unit.2 (sees _) one dom.2 test
    exact ⟨t, _, within, MvPolynomial.mem_supported.2 fun u m => Fibres.deg_le mA (vars u m), unit, eW, sums, bounded, natural⟩
  obtain ⟨t, _, finite⟩ := all C.top.self
  exact ⟨t, ⟨_, finite⟩, fun Y => (all Y).imp fun _ => .imp fun _ k => ⟨k, root finite (sees Y) (k.sums _)⟩⟩

end FormsAsCovers.Summit.Prime.Strong
