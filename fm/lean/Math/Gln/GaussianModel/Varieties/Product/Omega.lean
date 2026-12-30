import Gln.GaussianModel.Varieties.Product.FlatCycleProduct
import Gln.GaussianModel.Varieties.Product.ThickDiagonalTest
import Gln.GaussianModel.Varieties.Product.OmegaSheafSpan
import Gln.GaussianModel.Varieties.Tate.DefectContinuity

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
namespace GaussianVarieties.Product
open Filter Topology GaussianCohomology GaussianFoundations.Laurent RamanujanBound RamanujanBound.Variety GaussianVarieties.Class Function Marked
open GaussianFoundations (Site)
open Angles.Exact (halves)

variable {F R α β ν : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] [Fintype α] [Fintype β] [Fintype ν] {S T : Blocks} {γ : Germs F R} [IsHard (lin R)] [AlgClosed R]
  (X Y : Variety Qbar) [e : Embedded X S] [e' : Embedded Y T]

theorem tendsto_part [DecidableEq α] [IsHard (lin F)] [γ.HasSections] {b μ} [NeZero b] (t : γ.Test (S := S) b μ) {W : Problem S F α} (r : γ.RegularFrom b W) :
    Tendsto (fun s => μ (W.part s)) atTop (𝓝 (μ W)) := tendsto_test t r (fun _ => Subtype.coe_image_subset ..) (γ.tendsto_dim_part W)

variable (γ) in
theorem exists_jets : ∃ (V : ℕ → ClassSpace X R) (v : Λ X γ), IsUnit v ∧ γ.LimCl V v ∧ ∀ i, ClassSpace.ord R ((X.prod X).O.sub (e.thick (γ.un S i))) = 1 - S.volAt (γ.n i) • CorrespondenceSpace.mult (V i) := by
  let s := γ.stages S
  obtain ⟨c, C, H⟩ := Jets.exists_class_thick X R
  let z (i) : Jets.Size S := ⟨_, _, s.pos i, le_rfl⟩
  have z0 (i) : (0 : ℝ) < (z i).rank := Nat.cast_pos.2 (Finset.prod_pos fun _ _ => Nat.choose_pos le_add_self)
  choose J rJ bJ hJ using (H <| z ·)
  have := fun i => (rJ i).finite
  have m := bundle_mem (R := R) (s := s) (m := 1) (lt_max_of_lt_right one_pos : 0 < max C 1) z0 (fun i => (bJ i).mono le_rfl (by gcongr; simp))
    fun i => generated_cast .zero (by rw [one_smul]; exact (sub_self _).symm)
  obtain ⟨w, k, inv⟩ := exists_inverse m fun i => by
    have := (Weil.isNilpotent_ord_sub R (rJ i)).smul ((z i).rank : ℝ)⁻¹
    rwa [smul_sub, ← nsmul_one (A := ClassSpace X R), ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ (z0 i).ne'] at this
  have bd {w} : w ∈ multipliers R X s → γ.BoundedCl w := fun ⟨C, C0, h⟩ => have ⟨D, k⟩ := (Germs.LimCl.one (X := X) (γ := γ)).bounded
    ⟨C * D, k.mono fun i k => mul_one (w i) ▸ (h i 1).trans ((mul_le_mul_of_nonneg_left k C0).trans_eq (mul_assoc ..).symm)⟩
  have t := (tendsto_rank S ⟨one_pos, le_rfl⟩).comp γ.tendsto
  simp only [one_mul, Nat.ceil_natCast] at t
  refine ⟨_, _, (IsUnit.of_mul_eq_one_right _ (((bd k).lim.mul (bd m).lim).unique .one (congrFun inv))).smul (Units.mk0 _ (jetRank_pos S).ne'), (bd m).lim.smul t, fun i => ?_⟩
  rw [ord_sub, ← map_smul, smul_smul, comp_apply, mul_div_cancel₀ _ (γ.volAt_ne S i)]
  exact congrArg _ ((hJ i).trans (congrArg _ (smul_inv_smul₀ (z0 i).ne' _).symm))

set_option maxHeartbeats 600000 in
theorem cl_diagonal {V : ℕ → ClassSpace X R} {v} (l : γ.LimCl V v) (h : ∀ i, ClassSpace.ord R ((X.prod X).O.sub (e.thick (γ.un S i))) = 1 - S.volAt (γ.n i) • CorrespondenceSpace.mult (V i)) :
    γ.IsCycle (diagonal (S := S) F Unit .univ) ∧ γ.cl (X.prod X) (diagonal F Unit .univ) = 1 - Λ.mult v := by
  let m (p : S.Spot) := p.mark.sum (p.dual 1)
  rw [show diagonal F Unit .univ = (·, 1) '' Set.range m by ext; simp [diagonal, m, Pi.one_def]]
  suffices c : CutsOut (X := X.prod X) γ (.range m) fun i => e.thick (γ.un S i) from ⟨c.isCycle, c.cl_eq ((Germs.LimCl.one.sub l.mult).congr (h · |>.symm))⟩
  have ideal (p n) : ((m p).ideal ((S.prod S).units n)).map (Embedded.reduce (X := X.prod X)) = Jets.pairIdeal X 1 (S.units n) p := by
    change _ = Ideal.map (X.fst X).alg _ ⊔ Ideal.map (X.snd X).alg _
    simp only [Blocks.Mark.ideal, iSup_sum, Ideal.map_sup, Ideal.map_iSup, Ideal.map_mapₐ]
    refine congrArg₂ _ (iSup_congr fun i => ?_) (iSup_congr fun i => ?_) <;> refine congrArg (Ideal.map · _) (MvPolynomial.algHom_ext fun j => ?_) <;>
      refine ((congrArg (e.prodReduce e) (MvPolynomial.rename_X ..)).trans (MvPolynomial.aeval_X ..)).trans ?_
    exacts [congrArg (e.reduce · ⊗ₜ[Qbar] (1 : X.A)) (MvPolynomial.rename_X ..).symm, congrArg ((1 : X.A) ⊗ₜ[Qbar] e.reduce ·) (MvPolynomial.rename_X ..).symm]
  have sub : ∀ k ∈ Set.range m, ∀ᶠ i in γ.filter, e.thick (γ.un S i) ≤ (k.ideal ((S.prod S).units (γ.n i))).map (Embedded.reduce (X := X.prod X)) :=
    Set.forall_mem_range.2 fun p => .of_forall fun i => by simpa only [ideal, one_mul, Nat.ceil_natCast] using Jets.thick_le_pairIdeal (X := X) 1 (γ.un S i) p
  obtain ⟨c, ex, good⟩ := ((eventually_excess X).and (Jets.eventually_thick X)).exists
  have nat : ∀ᶠ a : (S.prod S).ι → ℝ in atTop, ∃ B : ℕ, ∀ i, ∃ v ∈ Set.Icc (c • γ.un S i) (B • γ.un S i), ∃ w ∈ Set.Icc (c • γ.un S i) (B • γ.un S i),
      Embedded.degree (X := X.prod X) (γ.round a i) = (e.unit v, e.unit w) := (eventually_ge_atTop fun _ => (c : ℝ)).mono fun a l =>
    ((γ.exists_Icc (l <| .inl ·)).and (γ.exists_Icc (l <| .inr ·))).exists.imp fun B h i => have ⟨v, a, x⟩ := Omega.exists_natural (h.1 i); have ⟨w, b, y⟩ := Omega.exists_natural (h.2 i)
      ⟨v, a, w, b, Prod.ext (congrArg e.degree x.symm) (congrArg e.degree y.symm)⟩
  refine ⟨sub, nat.mono fun a ⟨B, k⟩ => CutsOut.tendsto_of_le sub fun ε p => ?_, nat.mono fun a ⟨B, k⟩ i => ?_⟩
  · obtain ⟨s, H⟩ := ex B ε p
    refine ⟨m '' s, Set.image_subset_range .., Set.toFinite _, (γ.tendsto.eventually H).mono fun i H => ?_⟩
    obtain ⟨v, x, w, y, q⟩ := k i
    rw [← sub_le_iff_le_add', share, share, ← sub_div, div_le_iff₀ (γ.volAt_pos ..), Blocks.volAt_prod, ← sq, formsIn, formsIn, q,
      show Class.meet _ _ _ = ⨅ p ∈ s, Jets.pairIdeal X 1 (γ.un S i) p by simp only [Class.meet, iInf_image, ideal]; rfl]
    rw [inf_comm _ ((X.prod X).deg _), inf_comm _ ((X.prod X).deg _)]; exact H v x w y
  obtain ⟨v, ⟨x, -⟩, w, ⟨y, -⟩, q⟩ := k i
  obtain ⟨⟨v, rfl⟩, w, rfl⟩ := And.intro (exists_add_of_le x) (exists_add_of_le y)
  rw [q, unit_add, unit_add, unit_nsmul]; exact (good ⟨_, _, γ.un_pos_blocks S i, le_rfl⟩ v w).1

theorem mem_rational (x : Λ X γ.all) : x ∈ γ.all.rational X := (γ.all.span_cl X surjective_id).ge trivial

theorem regular_thick {b c : ℕ} (H : ∀ a : (S.prod S).ι → ℝ, (∀ k, c ≤ a k) → ∃ D, Estimates γ a (fun k => a (.inl k) - c) D) {W : Problem S F α} (r : γ.RegularFrom b W) :
    γ.RegularFrom (b + c) (thick W) ∧ ∀ a ≥ Sum.elim (fun _ => (b + c : ℝ)) fun _ => c, γ.defect (thick W) a = 0 := by
  refine (and_iff_right_of_imp fun h => ⟨(r.1.image _).union (Set.countable_range _), fun a l => h a (Sum.rec (fun _ => mod_cast l _) fun _ => (Nat.cast_le.2 le_add_self).trans (l _))⟩).2 fun a l => ?_
  obtain ⟨D, -, ⟨m, C, h⟩, -⟩ := H a (Sum.rec (fun k => (le_add_of_nonneg_left b.cast_nonneg).trans (l (.inl k))) (l <| .inr ·))
  exact ((h W).trans_eq (mul_eq_zero_of_right _ (Finset.sum_eq_zero fun q _ => r.2 _ fun k => le_add_of_le_of_nonneg (le_sub_iff_add_le.2 (l (.inl k))) q.cast_nonneg))).antisymm γ.defect_nonneg

theorem cl_thick {b} {N : Problem S _ Unit} (r : γ.all.RegularFrom b N) :
    γ.all.cl (X.prod X) (thick N) = Λ.pull (X.fst X) (γ.all.cl X N) * γ.all.cl (X.prod X) (diagonal _ Unit .univ) := by
  obtain ⟨V, v, -, l, h⟩ := exists_jets γ.all X
  obtain ⟨d, rd⟩ := exists_regular (cl_diagonal X l h).1 (Set.countable_range _)
  obtain ⟨c, H⟩ := (eventually_estimates S γ.all).exists
  obtain ⟨n, w, x, sum⟩ := Submodule.mem_span_set'.1 ((span_smoothOn S γ.all X).ge (mem_rational X (γ.all.cl X N)))
  choose B sm q using (x · |>.2)
  have known (k) : γ.all.cl (X.prod X) (thick (B k)) = Λ.pull (X.fst X) (x k).1 * γ.all.cl (X.prod X) (diagonal _ Unit .univ) := by
    have := ((SmoothOn.inl (sm k)).choose_spec (X.prod X) (e := (1 : GaussianFoundations.Laurent.Sym).toEmbedding) (A := ∅) rd (Set.forall_mem_range.2 fun _ _ => .of_fixed (by simp)) (liesOn_univ _)).2
    rwa [copy_refl, Set.union_comm, (cl_inl X X (SmoothOn.flat (sm k)).regular.choose_spec).2, q] at this
  obtain ⟨a, reg⟩ := (eventually_all.2 fun k : Option (Fin n) => have ⟨a, r⟩ : ∃ a, γ.all.RegularFrom a (k.elim N B) := k.rec ⟨b, r⟩ fun k => ⟨_, (SmoothOn.flat (sm k)).regular.choose_spec⟩
    (eventually_ge_atTop a).mono fun _ => r.mono).exists
  obtain ⟨b', kill⟩ := γ.all.killed_of_cl (X := X) (c := (·.elim (-1) w)) reg (by simp [q, sum])
  simp only [← sum, map_sum, map_smul, Finset.sum_mul, smul_mul_assoc, ← known]
  refine Module.eval_apply_injective ℝ (LinearMap.ext fun ℓ => ?_)
  obtain ⟨μ, t, val⟩ := exists_test γ.all (a + b' + 1 + c) (X.prod X) ℓ
  replace t := test_thick H t
  replace reg (k) := (reg k).mono (b := a + b' + 1) (by omega)
  obtain ⟨grid, C, -, high, k⟩ := id t
  have := kill _ grid C ⟨fun _ => (k _).1, fun _ _ _ => (k _).2 _ _⟩ fun a m k => (Nat.cast_le.2 (by omega)).trans (high a m k)
  simp only [fun k => (tendsto_part t (reg k)).limUnder_eq, fun k => val (regular_thick H (reg k)).1] at this
  simpa [neg_add_eq_zero] using this

variable (γ) in
theorem eventually_cl_pushed : ∀ᶠ M : ℕ in atTop, ∀ {J K L : Type} {m : J → S.Mark} {l : L → _} {ν c G} {a b d : ℕ} (j : K → _) (r : K → T.Mark) (f : K → Unit → _),
    Shows γ.all m l ν (fun _ => a) c G → b + M ≤ a → γ.all.RegularFrom b (joint m l j r ν (evens <| f · ·)) → γ.all.RegularFrom d (pushed j r G (evens <| f · ·)) →
      c • γ.all.cl Y (pushed j r G (evens <| f · ·)) = Λ.app (γ.all.cl (X.prod Y) (joint m l j r ν (evens <| f · ·))) (ray X γ.all a) := by
  obtain ⟨t, sub, span⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := ℝ) (γ.all.cl Y '' {B | SmoothOn S γ.all B})).1 (IsNoetherian.noetherian _)
  choose B sm q using fun x : t => sub x.2
  choose n h using fun x => (SmoothOn.inl (sm x)).inr
  filter_upwards [eventually_all.2 fun x => eventually_gt_atTop (n x)] with M big J K L m l ν c G a b d j r f shows le rJ rP
  refine sub_eq_zero.1 (Λ.eq_zero_of_dot fun y => ?_)
  rw [map_sub, sub_apply, sub_eq_zero]
  refine LinearMap.eqOn_span (f := (Λ.dot _).toLinearMap) (g := (Λ.dot _).toLinearMap) (Subtype.forall'.2 fun x => ?_) (span.le ((span_smoothOn S γ.all Y).ge (mem_rational Y y)))
  let o : Site ↪ Site := .trans .inl halves.toEmbedding
  let A := (Set.range (o.trans o))ᶜ
  have ev (x : UltraPower R γ.filter) : Lies A (evens x) := (lies_copyAlong ..).mono (by simp [A, o, Set.range_subset_iff])
  have od (x : UltraPower R γ.filter) : Lies A (odds (evens x)) := (congrArg _ (ClassSpace.copyAlong_twice ..)).mpr ((lies_copyAlong ..).mono (by simp [A, o, Set.range_subset_iff]))
  obtain ⟨n', k⟩ := SmoothOn.flat (sm x)
  obtain ⟨r₁, c₁⟩ := h x (X.prod Y) (e := o.trans o) (A := A) rJ (by rintro _ ⟨k | k, rfl⟩ _; exacts [ev _, od _]) (liesOn_copy _ (by simp [A]))
  obtain ⟨r₂, c₂⟩ := k Y (e := o.trans o) (A := A) rP (by rintro _ ⟨k | k, rfl⟩ _; exacts [ev _, (lying _ A).mul_mem (od _) (ev _)]) (liesOn_copy _ (by simp [A]))
  rw [(cl_inr Y X (SmoothOn.flat (sm x)).regular.choose_spec).2, q] at c₁
  rw [q] at c₂
  have := ray_vanish' (ℓ := Λ.chi.toLinearMap) (x := (c • γ.all.cl Y (pushed j r G (evens <| f · ·)) - Λ.app (γ.all.cl (X.prod Y) (joint m l j r ν (evens <| f · ·))) (ray X γ.all a)) * x.1)
    ((eventually_ge_atTop (a + d + n' + 1)).mono fun g lg => ?_) 0
  · simpa [Λ.dot_def, sub_mul, sub_eq_zero] using this
  have := big x
  have key := (shows.push (K := K ⊕ B x) (Sum.elim j fun _ => none) (Sum.elim r (·.1.1)) (Sum.elim (evens <| f · ·) (odds <| ·.1.2 ·)) fun _ => g).1
  rw [show joint (K := K ⊕ B x) m l _ _ ν _ = joint m l j r ν (evens <| f · ·) ∪ ((B x).inr S).map (copyAlong (o.trans o)) by
      simp only [joint, Sum.range_eq, Problem.inr, Problem.map, Set.image_eq_range _ (B x), ← Set.range_comp, Set.union_assoc, comp_def, ← ClassSpace.copyAlong_twice]; rfl,
    show pushed (K := K ⊕ B x) _ _ G _ = pushed j r G (evens <| f · ·) ∪ (B x).map (copyAlong (o.trans o)) by
      simp only [pushed, Sum.range_eq, Problem.map, Set.image_eq_range, Set.union_assoc, comp_def, ← ClassSpace.copyAlong_twice, Sum.elim_inr, Option.elim_none, map_one, mul_one]; rfl,
    dim_eq Y (r₂.mono (by omega)), γ.all.dim_eq_chi (X := X.prod Y) fun v l => r₁.2 v fun k => .trans (by cases k <;> exact Nat.cast_le.2 (by omega)) (l k), c₁, c₂,
    show Λ.line (X.prod Y) γ.all _ = _ from .trans (congrArg _ (funext (Sum.rec (by simp) (by simp)))) (box_ray a g).symm] at key
  simp only [ContinuousLinearMap.coe_coe, sub_mul, mul_sub, map_sub, sub_eq_zero, smul_mul_assoc, mul_smul_comm, map_smul, smul_eq_mul, mul_comm _ x.1, ← key, Λ.app_def,
    ← Λ.push_pull_mul, Λ.chi_push, Λ.box_def]
  exact congrArg _ (by ring)

theorem piece_eq {J : Type} (m : J → S.Mark) (s) (w : Option J → F) : Omega.piece m s w = (fun j => (j.elim .zero m, fun _ => w j)) '' s.insertNone := by
  simp [Omega.piece, Conds.problem, Conds.ofTuple, Set.image_image]

theorem shows_of_type {N : Problem S _ Unit} {a c} {f : Option S.Spot → _} (h : ∀ s w, γ.all.dim (N.map evens ∪ Omega.piece (·.mark) s (odds <| w ·)) a = c * pair s w f) :
    Shows γ.all (·.mark) (fun k : N => k.1.1) (·.1.2 ()) a c f := fun s ε p => by
  filter_upwards [(γ.all.tendsto_dim_part N a).eventually_lt_const (lt_add_of_pos_right _ p)] with t l
  refine Germs.isNear_iff.2 (eventually_forall_of_seq fun v => ?_)
  let w (j) := UltraPower.mk γ.filter (v · j)
  have T := γ.all.tendsto_dim (Sum.elim (fun k : t => k.1.1.1) fun j : s.insertNone => (j.1.elim .zero (·.mark) : S.Mark))
    (fun k (_ : Unit) => k.elim (evens <| ·.1.1.2 ()) (odds <| w ·.1)) (fun k _ i => k.elim (fun k => evens (γ.all.lift (k.1.1.2 ()) i)) (odds <| v i ·.1))
    (by rintro (k | k) _; exacts [(γ.all.is_lift _).copy _, mk_copyAlong ..]) a
  rw [show Set.range _ = (N.part t).map evens ∪ Omega.piece (·.mark) s (odds <| w ·) by
    rw [piece_eq, Problem.map, Problem.part, Set.image_image, Set.image_eq_range, Set.image_eq_range, ← Set.Sum.elim_range]
    exact congrArg _ (funext (Sum.rec (fun _ => rfl) fun _ => rfl))] at T
  have sub : (N.part t).map evens ⊆ N.map evens := Set.image_mono (Subtype.coe_image_subset ..)
  refine ((T.sub ((γ.all.tendsto_pair s v f).const_mul c)).abs.eventually_le_const (u := ε) ?_).mono fun i k => k.trans_eq' (congrArg₂ (fun x y => |x / y - _|) (.symm ?_) (S.cast_volume _).symm)
  · erw [← h s w, abs_of_nonneg (sub_nonneg.2 (γ.all.dim_anti (Set.union_subset_union_left _ sub)))]
    have := Tate.dim_modular γ.all (a := a) sub (Omega.piece (·.mark) s (odds <| w ·))
    erw [dim_copy, dim_copy] at this; linarith
  rw [realModuleDim_congr ((LinearEquiv.funUnique Unit R _).symm.submoduleMap _)]
  refine congrArg (fun A : Submodule R _ => rdim R A) (Submodule.ext fun x => ?_)
  have c (j : Option S.Spot) : (space (·.mark) (fun k : t => k.1.1.1) (γ.all.un S i) (γ.all.round a i) fun k => γ.all.lift (k.1.1.2 ()) i).cond j =
    (S.marked R (γ.all.un S i)).mark (j.elim .zero (·.mark)) := j.rec (Blocks.mark_zero (γ.all.un_pos_blocks S i)).symm fun _ => rfl
  simp only [Submodule.mem_map_equiv, Marked.solve, Submodule.mem_inf, Submodule.mem_iInf, mem_space, mem_sol, Set.forall_mem_range, Sum.forall, Fintype.sum_unique, and_assoc, c]
  exact .and ⟨fun h _ => h, (· ())⟩ (.and .rfl ⟨fun h k => h k.1 k.2, fun h k m => h ⟨k, m⟩⟩)

end GaussianVarieties.Product
