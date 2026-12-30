import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.Subquotient.GermSpan

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms RamanujanBound Ram Grand Grand.Variety Filter Topology Products Products.Rough Prime.Yoneda
open Grand.Limit (Divisors IsConvex)
open Free (act)
open NearSectionPair (Preserves)
open Model.Over (Flat AreUniformlyThick steady_mem)

section
variable {P F Ω : Type} [OpField F] [OpField Ω] [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {J J₀ : Site ↪ Site} {a b h o : Deg H}
  {E : Y.Sheaf H} {L : Flat fun _ => E.M} [Consts Y.C F] [Serves Y.C F] {S : Exchange Y.C F} {T : NearSectionPair H S} {φ : F →ₒ Ω} {W : Plane S φ T.reserved} {B : Prime.Ground}
  {A : B.Tame tripleUltrafilter} {U : Set Site}

def genericSpanFlaw (R : Prime.Inner Y H A) (U : Set Site) (x : Fin (R.n a) → Op A.L) (y : Fin (d + 1) → Subring.center Y.Ring) (h b : Deg H) : ℝ :=
  letI c (V : Finset (Fin (d + 1))) := b + V.card • h
  ∑ V, mass (R.swept U x (c V)) - 2 * R.spanRank U x c c fun V V' _ => (Koszul.coef y V V').1

theorem left_trans (s) : left Y (J₀.trans J) s = Y.seq (QuaternionForms.move J fun _ => mover Y J₀ s) := congrArg Y.seq <| funext fun q =>
  .trans (by rw [Pi.constRingHom_apply, Function.const_apply, mover_eq, mover_eq, QuaternionForms.Act.move_move]) (map_move J (fun s : _ → Y.Ring => s q) (fun _ _ => rfl) _).symm

theorem coef_term {y : Fin (d + 1) → Subring.center Y.Ring} (mem : ∀ j, (y j).1 ∈ Y.all.sec h) (A B : Finset (Fin (d + 1))) (i) (m : i ∈ A) :
    (if A.erase i = B then Koszul.sign i A • y i else 0).1 ∈ Y.all.sec ↑(A.card • h - B.card • h) := by
  split_ifs with e; exacts [zsmul_mem (by rw [← Finset.card_erase_add_one m, e, succ_nsmul]; exact sec_step (mem i) _) _, zero_mem _]

theorem defect_koszul_rows {K : Type} [OpField K] {M : GrMod (Y.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} [HasLengths M] (V : GradedSubmodules M) {y : Fin (d + 1) → Subring.center Y.Ring}
    (mem : ∀ j, (y j).1 ∈ Y.all.sec h) {c : Finset (Fin (d + 1)) → Deg H} (e : ∀ A, b + A.card • h = c A) : submoduleKoszulLength (Y.all.cen h <| y ·) h V b = ∑ A, dm (V.1 (c A)) -
      2 * dm ((Submodule.pi .univ fun A => V.1 (c A)).map (.pi fun B => ∑ A, (M.act (c A) (c B) (Y.all.of (B.card • h - A.card • h) (Koszul.coef y B A).1)).hom ∘ₗ .proj A)) := by
  obtain rfl := funext e
  rw [submoduleKoszulLength, homol, chains_zero]
  refine congrArg₂ (· - 2 * ·) ((congrArg (ex _) Submodule.pi_univ_bot.symm).trans (ex_pi ..))
    (congrArg (fun f => dm (Submodule.map f _)) (LinearMap.ext fun w => funext fun B => (Whole.diff_apply ..).trans (.symm ((LinearMap.sum_apply ..).trans ?_))))
  simp only [LinearMap.comp_apply, Koszul.coef, AddSubmonoidClass.coe_finsetSum, Tests.Filtration.of_sum (coef_term mem B _), map_sum, ModuleCat.hom_sum, LinearMap.sum_apply]
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun i m => (Fintype.sum_eq_single (B.erase i) fun A n => ?_).trans ?_)
  · rw [if_neg n.symm, ZeroMemClass.coe_zero, show ∀ g : Deg H, Y.all.of g 0 = 0 from fun g => by simpa using Tests.Filtration.of_add (F := Y.all) (g := g) (zero_mem _) (zero_mem _)]; simp
  rw [if_pos rfl, show B.card • h - (B.erase i).card • h = h by rw [← Finset.card_erase_add_one m]; module,
    show Y.all.of h (Koszul.sign i B • y i).1 = Koszul.sign i B • Y.all.of h (y i) from
      map_zsmul (AddMonoidHom.mk' (fun s : Y.all.sec h => Y.all.of h s) fun s t => Tests.Filtration.of_add s.2 t.2) _ ⟨_, mem i⟩, map_zsmul]; rfl

variable (T o a) in
structure Subquotient.IsTrue {near} (Q : Subquotient L J near) (Z : Subring Y.flat.Fn) (ρ : (Fin (d + 1) → Subring.center Y.Ring) → Deg H → Deg H → ℝ) : Prop where
  good ⦃b : Deg H⦄ : IsInside (b - a) → b + o ∈ Q.good
  fit : IsFit L T
  le : Q.K ≤ Q.N
  pure {b g : Deg H} {j : ℕ} {s : Y.Ring} : b ∈ Q.good → IsConvex (j • T.deg 1 - g).1 → s ∈ Y.all.sec g → IsUnit s →
    ∀ N ∈ [Q.K, Q.N], (N (b + g)).comap (act L b _ (left Y J s)) ≤ N b
  inj {b g : Deg H} {j : ℕ} {w y : Y.flat.Fn} : b ∈ Q.good → w * y ∈ Z → IsUnit (w * y) → y ∈ Y.wideSec g → w ∈ Y.wideSec ↑(j • T.deg 1 - g) →
    (Q.K (b + g)).comap (act L b _ y) ≤ Q.K b
  base ⦃Φ z z' : Deg H⦄ ⦃e : ℝ⦄ : Slant X Φ.1 z.1 z'.1 e → AreLegs z z' T →
    IsTorsion Φ z z' Q.lower ∧ ∀ ⦃b⦄, IsInside (b - a) → ∃ r, HasRank r (twists Φ z z') (b + o) Q.upper
  grows ⦃b h : Deg H⦄ ⦃y : Fin (d + 1) → Subring.center Y.Ring⦄ : IsInside (b - a) → IsConvex h.1 → (∀ j, (y j).1 ∈ Y.all.sec h) →
    Grows (fun v => submoduleKoszulLength (Y.all.cen h <| y ·) h Q.upper (b + o + T.deg v)) (ρ y h b)
  inside : ∀ b ∈ Q.good, IsInside (b - o - a)

variable {N : Sites T A} {k : Deg H → ℕ} {R : ∀ a : Deg H, IsConvex a.1 → N.Row L (a + o) (k a)} {x : Fin (k a) → Op A.L}

set_option maxHeartbeats 1600000 in
theorem exists_subquotient (g : Sites.Germ W R x) (pencils : W.HasPencils) (clears : T.Clears) (ample : ∀ b : Deg H, IsConvex b.1 → T.Ample L (b + o)) (fit : IsFit L T)
    (start : IsConvex o.1) {Z : Subring Y.flat.Fn} (jets : ∀ y ∈ Z, ∃ z, Prime.Yoneda.up T.ι z = y ∧ ∀ᶠ u in atTop, W.Commutes .univ u z) :
    ∃ U₀ : Set Site, U₀.Countable ∧ ∀ U ⊇ U₀, ∀ (count : U.Countable) (J : Site ↪ Site), .range J ⊆ Uᶜ →
      ∃ Q : Subquotient L (J.trans T.free) (nearSec (left Y (J.trans T.free)) Z ((Deg H).subtype ∘ₗ T.deg)),
        Q.N = g.span count ∧ Q.K = T.generic ⊥ ∧ Q.IsTrue a o T Z (genericSpanFlaw (Sites.inner R) U x) := by
  refine (g.grows pencils clears ample).imp fun U₀ => And.imp_right fun grows U le count J off => ?_
  replace grows := @grows U le count
  have fresh {b c : Deg H} {s} (m : s ∈ Y.all.sec ↑(c - b)) : (T.room count).Fresh b c (QuaternionForms.move T.free fun _ => mover Y J s) :=
    ⟨(exists_move_eq T.free fun _ => mover Y J s).elim fun g e => e ▸ fun _ => Y.hasSwaps.copy g (mover_mem J m),
      (compl_compl (T.free '' Uᶜ)).symm ▸ lies_move T.free (((lies_mover J s).mono off).of fun _ e => funext fun _ => e), left_trans (Y := Y) s ▸ steady_mem (mover_mem _ m)⟩
  have swept : HasSpanGenericRank (J.trans T.free) J o T (g.span count) (Sites.inner R) U x := by
    refine ⟨⟨g.row, start⟩, off, fun e s m => by simpa only [sub_zero, ← left_trans] using g.preserves count (fresh (b := 0) (c := e) (s := s) (by rwa [sub_zero])), fun b c s p q m => ?_⟩
    have row : IsConvex b.1 := Lat.conv (Divisors.add_mem p.isConvex g.row) (by simp)
    have f := fresh (b := b + o) (c := c + o) (s := s) (by rwa [add_sub_add_right_eq_sub])
    rw [← Prime.Inner.spanRank_unit _ _ ⟨row, Lat.conv (Divisors.add_mem q row) (by simp), fun _ => mover_mem J m⟩]
    refine (grows (ι := Unit) (κ := Unit) (fun _ => p.above) (fun _ => sub_add_sub_cancel' b a c ▸ (p.add q).isConvex) fun _ _ => f).congr fun v => congrArg (· / _) ?_
    refine (length_map_of_injective (f := .proj ()) (fun _ _ e => funext fun _ => e) _).symm.trans (congrArg dm (SetLike.coe_injective ?_))
    simp only [Submodule.map_coe, Set.image_image, LinearMap.proj_apply, NearSectionPair.push_apply, Fintype.sum_unique, f.lim, ← left_trans]
    exact Set.ext fun _ => ⟨fun ⟨w, k, e⟩ => ⟨_, k () trivial, e⟩, fun ⟨w, k, e⟩ => ⟨fun _ => w, fun _ _ => k, e⟩⟩
  have kept : Scalars (g.span count) := fun _ _ => g.preserves_scalar count
  have shut {b} (p : IsInside (b - a)) : IsGenericallyClosed (g.span count) (T.deg 1) (b + o) := by
    have big := ample b (add_zero b ▸ swept.row (g := 0) p Grand.Limit.IsConvex.zero)
    have scalars := (T.room count).preserves_scalar g.𝒵
    obtain ⟨σ, t, -⟩ := (pencils.spans fun _ : Unit => big).exists_rate (N := fun v => .pi .univ fun _ => (T.room count).span g.𝒵 (b + o + T.deg v))
      (by rintro v w z m _ ⟨x, k, rfl⟩ r -; rw [NearSectionPair.on_scalar]; exact (scalars m).2 (by simp) (k r trivial))
    exact isShut_generic_of_tendsto (swept.row p start) (add_zero (b + o) ▸ swept.rate (g := 0) p Grand.Limit.IsConvex.zero) (NearSectionPair.tendsto_generic scalars (pencils.doubling big)
      (t.diag.congr fun n => congrArg (· / _) (by rw [NearSectionPair.total, ← Submodule.pi_top .univ, mass_pi, mass_pi, Fintype.sum_unique, Fintype.sum_unique, mass_sub le_top]; rfl)))
  have comm (s) (y) (m : y ∈ Z) : Commute (left Y (J.trans T.free) s) y := let ⟨z, e, k⟩ := jets y m
    e ▸ (Apart.commute ⟨_, (Prime.Yoneda.up T.ι).lies_iff.2 k.exists.choose_spec.lies, (lies_left _ s).mono ((Set.range_comp_subset_range J T.free).trans T.off_free.subset_compl_right)⟩).symm
  have large (y m) := (jets y m).imp fun _ => And.imp_right tendsto_square.eventually
  have units {b y} (p : IsInside (b - a)) (m : y ∈ Z) (unit : IsUnit y) (c : Deg H) (q : IsConvex (c - (b + o)).1) : IsGenericUnit L (T.deg 1) c y := by
    obtain ⟨z, rfl, k⟩ := large y m
    have big := sub_add_cancel c o ▸ ample (c - o) (Lat.conv (swept.row p q) (by simp; abel))
    obtain ⟨l, ⟨B⟩⟩ : ∃ l, Nonempty (T.Sited L N.order c l) := by simpa using big.exists_sited N.order le_rfl
    exact k.mono fun n k ε pos => (le_square (clears.tendsto_ker big.self B.1 W k.nonneg k.poly k.lies
      (isUnit_iff_rank.2 (((Prime.Yoneda.up T.ι).rank_map z).symm.trans (isUnit_iff_rank.1 unit)))) pos).mono fun j l => by rwa [deg_diag, deg_diag] at l
  let Q : Subquotient L (J.trans T.free) (nearSec (left Y (J.trans T.free)) Z ((Deg H).subtype ∘ₗ T.deg)) := by
    refine ⟨And.left, mul_mem_nearSec comm, fun {_ s} m => ⟨steady_mem (mover_mem _ m), AddSubgroup.subset_closure ⟨s, .of 0 (by simpa), 1, one_mem _, mul_one _⟩⟩,
      T.generic ⊥, g.span count, (· + o) '' {b | IsInside (b - a)}, ?_, ?_, preserves_torsion, fit.socle, ?_, fun {b} c => ?_, ?_⟩
    · rintro _ ⟨b, p, rfl⟩; exact swept.row p start
    · rintro _ e ⟨b, p, rfl⟩ c; exact ⟨b + e, show IsInside _ from add_sub_right_comm b e a ▸ p.add c, add_right_comm ..⟩
    · rintro _ _ s ⟨b, p, rfl⟩
      refine IsGenericallyClosed.keeps (fun n => add_right_comm b _ o ▸ shut (add_sub_right_comm b _ a ▸ p.add (nsmul_mem (S := cone H) (T.isConvex zero_le_one) n))) fit.legs fit.thick fit.big
        swept.fresh comm (fun y m => ?_) fun _ => units p
      obtain ⟨z, rfl, k⟩ := large y m
      exact k.mono fun n k => deg_diag T n ▸ g.preserves_jets count (k.mono (Set.subset_univ _))
    · exact fit.isRight (ρ := 0) (isShut_generic_of_tendsto c (fit.null c) (fit.null c).diag) (fun _ _ m => preserves_torsion (steady_mem m))
        (fun e q => fit.null (a := b + e) (Divisors.add_mem c q)) fun _ _ _ p => .of_forall fun _ => (sub_self _).trans_lt p
    · rintro _ ⟨b, p, rfl⟩; exact fit.isRight (shut p) kept (fun _ => swept.rate p) fun _ c _ => swept.slow p c
  have upper {b e : Deg H} (p : IsInside (b - a)) (c : IsConvex e.1) : Q.upper.1 (b + o + e) = g.span count _ := Q.gen_eq (Q.up ⟨b, p, rfl⟩ c)
  refine ⟨Q, rfl, rfl, fun b p => ⟨b, p, rfl⟩, fit, g.torsion_le count, ?_, ?_, fun Φ z z' e slant legs => ?_, fun b h y p c mem => ?_,
    by rintro _ ⟨b, p, rfl⟩; rwa [add_sub_cancel_right]⟩
  · rintro _ _ _ _ ⟨b, p, rfl⟩ k m u
    have c := swept.row p start
    exact List.forall_mem_cons.2 ⟨(isShut_generic_of_tendsto c (fit.null c) (fit.null c).diag).pure fit.legs fit.thick fit.big (fun _ _ m => preserves_torsion (steady_mem (mover_mem _ m))) k m u,
      List.forall_mem_singleton.2 ((shut p).pure fit.legs fit.thick fit.big swept.fresh k m u)⟩
  · rintro _ e j w y ⟨b, p, rfl⟩ m unit u v
    have c := swept.row p start
    obtain ⟨i, l, key⟩ := ((eventually_ge_atTop j).and ((isShut_generic_of_tendsto c (fit.null c) (fit.null c).diag).divide (fun _ _ m => preserves_torsion (steady_mem m))
      (units p m unit _ (by rw [sub_self]; exact Grand.Limit.IsConvex.zero)))).exists
    replace v : w ∈ Y.wideSec ↑(i • T.deg 1 - e) := Model.Over.wideSec_mono (sub_le_sub_right (nsmul_le_nsmul_left (T.nonneg zero_le_one) l) _) v
    refine fun x k => key (preserves_torsion (sub_add_cancel (i • T.deg 1) e ▸ Y.wide.mul v u)) ?_
    rw [Submodule.mem_comap, ← Free.act_act L (wide_step u _) (add_sub_add_left_eq_sub _ e (b + o) ▸ v)]; exact (preserves_torsion v).2 (add_sub_add_left_eq_sub ..) k
  · have t := isTorsion _ L T E.regular fit.thick fit.big slant legs (K := Q.lower) (fun _ => Q.tors_eq) fit.null
    exact ⟨t, fun b p => ⟨_, swept.hasRank p fit slant legs t fun _ => upper p⟩⟩
  generalize Q.upper = V at upper
  have many (n : ℕ) : IsConvex (n • h).1 := nsmul_mem (S := cone H) c n
  have fixed (z : Subring.center Y.Ring) : mover Y J z = z := let ⟨γ, e⟩ := exists_mover J z.1; e.trans (smul_center γ z)
  have coef (A B) : (Koszul.coef y B A).1 ∈ Y.all.sec ↑(B.card • h - A.card • h) := by rw [Koszul.coef, AddSubmonoidClass.coe_finsetSum]; exact sum_mem (coef_term mem B A)
  have f (A B : Finset _) : (T.room count).Fresh (b + A.card • h + o) (b + B.card • h + o) (QuaternionForms.move T.free fun _ => (Koszul.coef y B A).1) :=
    fixed _ ▸ fresh (by rw [add_sub_add_right_eq_sub, add_sub_add_left_eq_sub]; exact coef A B)
  refine ((tendsto_finsetSum .univ fun (A : Finset (Fin (d + 1))) _ => swept.rate p (many A.card)).sub ((grows (fun A : Finset _ => (add_sub_right_comm b _ a ▸ p.add (many A.card)).above)
    (fun A : Finset _ => (add_sub_right_comm b _ a ▸ p.add (many A.card)).isConvex) fun B A => f A B).const_mul 2)).congr fun v => ?_
  rw [← Finset.sum_div, mul_div, ← sub_div]
  have same (n : ℕ) : g.span count (b + o + n • h + T.deg (whole v)) = V.1 _ := by
    rw [add_assoc (b + o)]; exact (upper (e := n • h + _) p (Divisors.add_mem (many n) (T.isConvex (by simp [whole_apply, Prod.le_def])))).symm
  refine congrArg (· / _) (.trans ?_ (defect_koszul_rows V mem (c := fun A => b + A.card • h + o + T.deg (whole v)) fun _ => by abel).symm)
  refine congrArg₂ (· - 2 * ·) (Finset.sum_congr rfl fun A _ => by rw [add_right_comm b _ o]; exact congrArg dm (same _))
    (congrArg dm (congrArg₂ Submodule.map (LinearMap.ext fun w => funext fun B => ?_) (congrArg _ (funext fun A => by rw [add_right_comm b _ o]; exact same _))))
  rw [NearSectionPair.push_apply, LinearMap.pi_apply, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun A _ => by rw [(f A B).lim, moved_act _ L (coef A B) (by abel), left_trans, fixed]; rfl

end

theorem exists_germ_defect_bound (d R : ℕ) : ∃ n : ℕ, ∃ C > (0 : ℝ), ∀ {P F K : Type} [OpField F] [Divisors P] {X : Summit.Model P d} {Y : X.Over} {H} {E : Y.Sheaf H}
    {L : Flat fun _ => E.M} [Consts Y.C F] {S : Exchange Y.C F} {T : NearSectionPair H S} {J near Z ρ} {Q : Subquotient L J near} [Ring K] [BigLength K] {O φ}
    {V : GrMod _ (GenericFibreTheory.Rational.Spaces K)} {a b o h Φ z z' : Deg H} {y} {e I I' : ℝ}, Q.IsTrue a o T Z ρ → Q.IsModule O φ V →
    (∀ g : Deg H, ∀ s ∈ Y.all.sec g, φ (O.hom (Y.all.of g s)) = fun _ => left Y J s) → Slant X Φ.1 z.1 z'.1 e → e ≤ R → AreLegs z z' T → IsInside (b - a) → IsConvex h.1 →
    Lat.Divides Y y h (d • h.1) → (∀ j ≤ n, ρ y h (b + j • h) ≤ I) → 0 ≤ I → I < I' →
    ∀ᶠ m : ℝ in atTop, ∀ᶠ p : ℝ in atTop, ∀ ⦃v u⦄, Fits R m p v → Fits R m p u → ∀ k ≤ R, ∀ (𝔸 : Axes (Y.all.deg H) d) [Transport.Same (Y.all.axes H) 𝔸],
      𝔸.h = h + twists Φ z z' v → Robustness.Ranks.koszulHomologyLength₃ (O.axes 𝔸) V (b + o + k • h + twists Φ z z' u) ≤ C * I' * (p * m) := by
  obtain ⟨n, C, pos, main⟩ := exists_defect_map_proj_le d R
  refine ⟨n, C, pos, ?_⟩
  intro P F K _ _ X Y H E L _ S T J near Z ρ Q _ _ O φ V a b o h Φ z z' y e I I' t mod old slant few legs inside c div small I0 lt
  have many (j : ℕ) : IsConvex (j • h).1 := nsmul_mem (S := cone H) c j
  have row (j : ℕ) : IsInside (b + j • h - a) := add_sub_right_comm b _ a ▸ inside.add (many j)
  refine (main (N := Q.upper) slant few (t.base slant legs).1 (Q.round (t.good inside)) c div (fun j => add_right_comm b _ o ▸ (t.base slant legs).2 (row j))
    (fun j l => ⟨_, small j l, (t.grows (row j) c div.mem).congr fun v => ?_⟩) I0 lt).mono fun m => (Eventually.mono · fun p k v u x w j l 𝔸 _ eq =>
      (mod.subquotient_koszulDefect_le old 𝔸 (eq ▸ Divisors.add_mem c (slant.isConvex x.1)) (Q.up (Q.up (t.good inside) (many j)) (slant.isConvex w.1))).trans (k x w j l 𝔸 eq))
  obtain ⟨_, _, k⟩ := legs v.1 v.2
  exact congrArg (· / _) (defect_eq_of_unit_twist _ _ (k.trans (by ext; simp [twists, whole_apply]; ring))).symm

end FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
