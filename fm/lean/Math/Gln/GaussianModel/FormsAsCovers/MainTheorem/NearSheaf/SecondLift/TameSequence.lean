import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.SecondLift.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.SecondLift.DirectSumSheaf
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.FirstSlices.Defs

set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Near.Second

open CategoryTheory QuaternionForms Grand Grand.Limit RamanujanBound Finset Model Model.Over
open Products (Shifted)
open Products.Lat (Stage Point)
open Products.First (ray summand_apply)

variable {P ι : Type} [Divisors P] {d m C : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {F : Products.Lat.Frame ι X H} {E : Stage F} {s : Point}
  {ν : Bool → ι → PolyFun (Deg H) →ₗ[ℝ] ℝ} {D : ∀ n, Double F.n₀ (sheafAt E n)}

theorem deg_nsmul (k : ℕ) (s : Point) (n) : F.deg (k • s) n = k • F.deg s n := by
  induction k with
  | zero => rw [zero_smul, zero_smul, F.deg_zero]
  | succ k h => rw [succ_nsmul, succ_nsmul, F.deg_add, h]

theorem coker_zero {Y : X.Over} (M : Y.Mod H) (a) : coker M a a 0 = dim M a := by
  have := Tests.Filtration.of_add (zero_mem (Y.all.sec ↑(a - a))) (zero_mem _)
  rw [add_zero, left_eq_add] at this
  rw [coker, Model.reach, this, map_zero]; simp

theorem exists_whole (L : ∀ σ n, (D n).Lift m C (F.deg s n) (ν σ n)) (face : s .slow = 0) (above : ∀ n, ∃ δ > (0 : ℝ), δ • H.1 ≤ F.deg 1 n) :
    ∃ (S : ∀ n, (D n).Y'.Mod H) (_ : ∀ n, Summand (D n).F.M (S n)) (_ : ∀ n, Summand ((D n).F.M.twist (F.deg (m • s) n)) (S n)) (_ : ∀ σ n, Summand (L σ n).Φ.M (S n)), F.IsTame E.unit S := by
  choose S A eq using fun n => exists_sum (Sum.elim (Bool.rec (D n).F ((D n).F.twist _ (F.convex_deg (m • s) n))) (L · n |>.Φ))
  let t : Bool ⊕ Bool × Fin m → ℕ := Sum.elim (Bool.rec 0 m) (·.2 + 1)
  have le (n a b x) : coker (S n).M a b x ≤ ∑ i, coker (D n).F.M (a + F.deg (t i • s) n) (b + F.deg (t i • s) n) x := by
    rw [coker, ← reach_one, eq, eq, ← sum_sub_distrib, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [reach_one]
    refine add_le_add (sum_le_sum fun i _ => le_of_eq ?_) (sum_le_sum fun σ _ => ((L σ n).coker_le a b x).trans_eq (sum_congr rfl fun k _ => by rw [deg_nsmul]; rfl))
    cases i
    · rw [show F.deg (t (.inl false) • s) n = 0 from (deg_nsmul 0 s n).trans (zero_smul ..), add_zero, add_zero]; rfl
    · exact congrArg (dim (D n).F.M (b + F.deg (m • s) n) - Rk.real ·.hom.range ⊥) (Over.Sheaf.mul_twist (g := F.deg (m • s) n) (a := a) (b := b) (D n).F.M x)
  refine ⟨_, (A · (.inl false)), (A · (.inl true)), fun σ n => A n (.inr σ), isTame_quotient ⟨_, _, _, E.pos, isTame_double E D above⟩ S (t := (t · • s)) (fun _ => by simp [face])
    (fun n a => by simpa only [coker_zero] using le n a a 0) fun n a v r h x p q => (le ..).trans ?_⟩
  rw [← nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ _ fun i _ => add_right_comm a _ v ▸ h i x p q

theorem isTrue_one {Y : X.Over} (M : Y.Mod H) (t : Deg H) : IsTrue (M := M.twist t) (N := M) t fun a b => (M.act (a + t) b 1).hom := by
  rintro a b _ _ rfl rfl x v; simp only [M.act_one]; rfl

abbrev stageCopy {S : ∀ n, (D n).Y'.Mod H} (A : ∀ n, Summand (D n).F.M (S n)) (tame : F.IsTame E.unit S) : Products.Lat.Copy E ⟨_, _, S, E.pos, tame⟩ where
  lim n a b := .mk' (fun u => (A n).lift (A n) ((D n).copy.map a b (ModuleCat.ofHom u)).hom) fun u v =>
    (congrArg ((A n).lift (A n)) (congrArg ModuleCat.Hom.hom (((D n).copy.map a b).map_add (ModuleCat.ofHom u) (ModuleCat.ofHom v)))).trans (((A n).lift (A n)).map_add ..)
  comp {n _ _ c} p q u v := (congrArg ((A n).lift (A n) ·.hom) ((D n).copy.comp (c := c) p q (ModuleCat.ofHom u) (ModuleCat.ofHom v))).trans ((A n).lift_comp (A n) (A n) ..).symm
  rank {n} _ _ _ _ _ _ u p q := congrArg (· / _) (((A n).mapRank_lift _).trans ((D n).copy.rank p q u))
  scalar {n a b _} p _ l := by
    change (A n).lift (A n) ((D n).copy.map a b (Over.mul (sheafAt E n).M a b _)).hom = _ ∘ₗ (A n).lift (A n) ((D n).copy.map a a (𝟙 _)).hom
    rw [(D n).copy.scalar p l, (D n).map_id p]; exact LinearMap.ext fun v => map_mul_apply (A n).i ((A n).p.app a v)
  hom {n _} u := (A n).shifted (A n) (Shifted.ofHom ((D n).copy.hom u.toHom)).comm
  app {n _} u _ p _ := congrArg ((A n).lift (A n) ·.hom) (((congrArg (_ ≫ ·) ((D n).F.M.act_one _)).trans (Category.comp_id _)).trans ((D n).copy.app u.toHom p))

set_option maxHeartbeats 800000 in
theorem exists_stage (L : ∀ σ n, (D n).Lift m C (F.deg s n) (ν σ n)) (face : s .slow = 0) (above : ∀ n, ∃ δ > (0 : ℝ), δ • H.1 ≤ F.deg 1 n) :
    ∃ E', Nonempty (Products.First.Lift s m C ν E E') := by
  obtain ⟨S, A, T, B, tame⟩ := exists_whole L face above
  have deg (k : Fin m) (n) : F.deg (k.1 • s) n + (k.rev.1 + 1) • F.deg s n = F.deg (m • s) n := by rw [deg_nsmul, deg_nsmul, ← add_smul]; congr 1; grind
  let twin (n) : Shifted (S n) 0 := (T n).shifted (T n) (Shifted.central _ 0 1).comm
  have one (n a) : (twin n).app a a = (T n).lift (T n) .id := congrArg ((T n).lift (T n)) (congrArg ModuleCat.Hom.hom (((D n).F.M.twist (F.deg (m • s) n)).act_one a))
  have part (n a) : (Products.First.summand (E := ⟨_, _, S, E.pos, tame⟩) twin n).1 a = ((T n).i.app a).hom.range := (summand_apply ..).trans ((congrArg _ (one n a)).trans (T n).range_lift)
  have up (n a v) : ((T n).shifted (A n) (isTrue_one _ _)).app a (a + F.deg (m • s) n) ((T n).i.app a v) = (A n).i.app _ v :=
    ((T n).lift_apply (A n) _ v).trans (congrArg _ congr($((D n).F.M.act_one _) v))
  refine ⟨_, ⟨{
    copy := stageCopy A tame, twin, unit := rfl, ρ := (L · · |>.ρ), isHeart := (L · · |>.isHeart)
    isProj := fun n a _ v => by rw [one]; exact congr($((T n).lift_comp (T n) (T n) .id .id) v)
    up := fun n => (T n).shifted (A n) (isTrue_one _ _)
    hom := fun σ n _ u => (B σ n).shifted (B σ n) ((L σ n).hom u).comm
    cover := fun σ k n => (T n).shifted (B σ n) ((L σ n).isTrue_part (deg k n))
    rank := fun {σ n} _ _ _ _ a b u x y p q => ((B σ n).mapRank_lift fun j i => ModuleCat.ofHom (((L σ n).hom (u j i)).app (a i) (b j))).trans ((L σ n).rank u x y p q)
    hom_comp := fun {σ n} _ _ _ _ _ _ _ _ u v w p _ e k sum => (sum_congr rfl fun _ _ => (B σ n).lift_comp (B σ n) (B σ n) ..).trans
      ((map_sum ..).symm.trans (congrArg _ ((L σ n).hom_comp (F.convex_deg s n) u v w p e k sum)))
    bij := ?_, onto := ?_, natural := ?_ }⟩⟩
  · rintro n a _ p rfl
    rw [part, show ((stageCopy A tame).lim n (a + F.deg (m • s) n) _ .id).range = ((A n).i.app _).hom.range from
      (congrArg ((A n).lift (A n) ·.hom |>.range) ((D n).map_id (a := a + F.deg (m • s) n) (Divisors.add_mem p (F.convex_deg _ n)))).trans (A n).range_lift]
    refine ⟨by rintro _ ⟨v, rfl⟩; exact ⟨v, (up n a v).symm⟩, ?_, by rintro _ ⟨v, rfl⟩; exact ⟨_, ⟨v, rfl⟩, up n a v⟩⟩
    rintro _ ⟨v, rfl⟩ _ ⟨w, rfl⟩ e
    exact congrArg _ (Function.LeftInverse.injective ((A n).left _) ((up n a v).symm.trans (e.trans (up n a w))))
  · intro σ n a p
    refine .trans ?_ ((congrArg ((B σ n).lift (B σ n) · |>.range) ((L σ n).hom_one (a := a) (F.convex_deg s n)
      (convex_of p (F.convex_deg (m • s) n) zero_le_one))).trans (B σ n).range_lift).symm
    refine le_antisymm (iSup_le fun k _ ⟨_, _, e⟩ => ⟨_, e⟩) ?_
    rintro _ ⟨v, rfl⟩
    obtain ⟨v, rfl⟩ := (L σ n).onto a v
    rw [← univ_sum_single v, map_sum, map_sum]
    refine Submodule.sum_mem _ (Fin.rev_surjective.forall.2 fun k _ => Submodule.mem_iSup_of_mem k ?_)
    obtain ⟨y, e⟩ := (L σ n).part_onto (a := a) (deg k n) (v k.rev)
    exact ⟨_, (part n _).ge ⟨y, rfl⟩, ((T n).lift_apply (B σ n) _ y).trans (congrArg _ e)⟩
  intro σ k n t a b u p _ q v x w y e
  obtain ⟨v, rfl⟩ := (part n a).le x
  obtain ⟨w, rfl⟩ := (part n b).le y
  have copy {b} (q : a + F.deg (m • s) n + t = b) : ((stageCopy A tame).hom u).app (a + F.deg (m • s) n) b ((A n).i.app _ v) =
      (A n).i.app b ((D n).copy.map (a + F.deg (m • s) n) b (ModuleCat.ofHom (u.app _ _)) v) := by
    subst q
    exact ((A n).lift_apply (A n) _ v).trans (congrArg _ (congr($((D n).F.M.act_one _) _).trans
      congr($((D n).copy.app (a := a + F.deg (m • s) n) u.toHom (Divisors.add_mem p (F.convex_deg _ n))) v)))
  obtain rfl := Function.LeftInverse.injective ((A n).left _) ((up n b w).symm.trans (e.trans ((congrArg _ (up n a v)).trans (copy (by rw [add_right_comm, q])))))
  exact ((T n).lift_apply (B σ n) ..).trans ((congrArg _ ((L σ n).part_natural (deg k n) u (Divisors.add_mem p (F.convex_deg _ n)) q v)).trans
    (((B σ n).lift_apply (B σ n) ..).symm.trans (congrArg _ ((T n).lift_apply (B σ n) _ v).symm)))

variable (F) in
abbrev along (θ : ℚ≥0) (n : ι) : (convex P).Convex := ⟨F.deg (θ • ray) n, F.convex_deg _ n⟩

theorem deg_along {θ : ℚ≥0} (pos : 0 < θ) (n) : Deg (along F θ n) = Deg H := by
  refine le_antisymm (fun _ => (Model.Hom.refl X).isPull.mem_deg (H := along F θ n) (F.deg _ n).2) fun _ => (Model.Hom.refl X).isPull.mem_deg (H := H) ?_
  obtain ⟨c, p, k⟩ := F.ample n
  have : IsConvex ((θ * c)⁻¹ • (F.deg (θ • ray) n).1 - H.1) := Set.mem_of_eq_of_mem (by
    simp [Products.Lat.Frame.deg, ray, show (univ : Finset Products.Lat.Dir) = {.one, .two, .fast, .slow, .round, .rest} from rfl]
    match_scalars <;> field_simp) (Divisors.smul_mem (inv_pos.2 p).le (Divisors.add_mem (Divisors.add_mem (F.convex_dir .two n) (F.convex_dir .round n))
      (show IsConvex ((F.dir .rest n).1 - c • H.1) from k)))
  exact ⟨_, Set.mem_of_eq_of_mem (by dsimp; module) (Divisors.add_mem this (Divisors.smul_mem zero_le_two H.2)), this⟩

theorem le_width : d + 1 ≤ width d := by
  have : d ≤ (scale d).b₁ := by rw [Scale.b₁, Scale.reach, show (scale d).b₀ = 0 from rfl, zero_add]; exact le_trans (by omega) (le_mul_of_one_le_right (by omega) (by omega))
  rw [width]; omega

variable (d) in
def weights (k : Fin (width d)) : ℝ := ∑ n : Fin (d + 1), if n.1 = k.1 then 2 * Copy.share (scale d) * ((scale d).coef n).re else 0

theorem nonempty_sheaf (Y : X.Over) : Nonempty (Y.Sheaf H) := by
  obtain ⟨M, _⟩ : ∃ M : Y.Mod H, ∀ a, Subsingleton (M.obj a) :=
    ⟨{ obj _ := .of _ Unit, act _ _ := 0, act_of_ne _ _ := rfl, act_one _ := rfl, act_mul _ _ _ _ := rfl }, fun _ => inferInstanceAs (Subsingleton Unit)⟩
  have plain : IsPlain M := ⟨fun _ => .of_split (N := Fin 0 → Y.C) 0 0 fun _ => Subsingleton.elim .., fun _ => ⟨0, 0, Rk.eq_zero (Subsingleton.elim ..).le, fun _ _ => Subsingleton.elim ..⟩⟩
  have reg : Over.IsRegular M := fun g _ => by simpa using (good_iff_exact (𝔸 := Y.all.axes H) (M := M) (g := g)).2 (fun _ _ => iff_of_true (Subsingleton.elim ..) ⟨0, Subsingleton.elim ..⟩) 0
  exact ⟨M, plain, reg, reg.thick (plain.isOver · |>.finite) fun _ p => ⟨1, one_pos, fun _ _ _ =>
    (Rk.real_eq_zero (Subsingleton.elim ..).le).trans_le (add_nonneg ENNReal.toReal_nonneg p.le)⟩⟩

theorem hasLifts_stage {θ : ℚ≥0} (pos : 0 < θ) (above : ∀ n, ∃ δ > (0 : ℝ), δ • H.1 ≤ F.deg 1 n) (e : ∀ n, Deg (along F θ n) = Deg H) {γ : ∀ n, Deg (along F θ n)} (p : ∀ n, 0 ≤ (γ n).1)
    {ℓ : Bool → ∀ n, PolyFun (Deg (along F θ n)) →ₗ[ℝ] ℝ} (sum : ∀ n χ, ℓ true n χ + ℓ false n χ = 0) (small : ∀ σ n (Y : X.Over), HasNorm Y (γ n) (ℓ σ n) (slack d)) :
    Products.First.HasLifts F θ (width d) (bound d) (weights d) fun σ n => Copy.share (scale d) • euler X.self (e n) (ℓ σ n) := by
  refine ⟨pos, fun n _ E => ?_, fun E => ?_, fun σ n Y =>
    let ⟨_, L⟩ := hasLifts d (e n) (ℓ := (ℓ · n)) F.big (p n) (small · n Y) F.n₀ (nonempty_sheaf Y).some; ⟨_, (L σ).some.isHeart⟩⟩
  · generalize GradedComplexes.hilbert E = χ
    simp only [weights, sum_mul]
    rw [sum_comm, Fintype.sum_bool]
    simp only [ite_mul, zero_mul, show ∀ (i : Fin (d + 1)) (k : Fin (width d)), i.1 = k.1 ↔ Fin.castLE le_width i = k from
      fun i k => Fin.val_inj (a := Fin.castLE le_width i) (b := k), Fintype.sum_ite_eq]
    simp only [mul_assoc, ← mul_sum]
    change _ * (charge _ X.self (pushed (e n) χ) + ℓ true n (pushed (e n) χ)) + _ * (charge _ X.self (pushed (e n) χ) + ℓ false n (pushed (e n) χ)) =
      2 * (_ * charge _ X.self (pushed (e n) χ))
    linear_combination Copy.share (scale d) * sum n (pushed (e n) χ)
  choose D L using fun n => hasLifts d (e n) (ℓ := (ℓ · n)) F.big (p n) (small · n _) F.n₀ (sheafAt E n)
  exact exists_stage (D := D) (fun σ n => (L n σ).some) (by simp [ray]) above

end FormsAsCovers.Summit.Near.Second
