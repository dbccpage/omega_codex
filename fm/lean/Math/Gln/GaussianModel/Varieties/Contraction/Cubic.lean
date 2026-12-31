import Gln.GaussianModel.Varieties.Contraction.GradedSubmodules
import Gln.GaussianModel.Varieties.Contraction.KoszulExactness
import Gln.GaussianModel.Varieties.Fibre.Cubic.Main
import Gln.GaussianModel.Varieties.Fibre.Cubic.Cubic
import Gln.GaussianModel.Varieties.Fibre.Cubic.AffineInTwist

set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianVarieties.Contract
open Filter Topology Module RamanujanBound Function Finset Local Local.Value GaussianCohomology
open Jets (rlen)

attribute [local irreducible] Value.eval Value.pure Value.map Mod.tensAct Value.sub Value.part Value.mark constAct

variable {A α : Type} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] [Algebra A Qbar] [Fintype α] {T : Blocks}

namespace Layout
variable {Λ : Type} [Ring Λ] [BigLength Λ] {G : Local A} (L : Layout T G) (X : Variety A) [Embedded X T] [Jets.Base X] (z : G.O)

def Within (a : ℤ) (n : ℕ) (s δ : ℝ) (M : G.Mod Λ (L.integral X)) (N : ℤ → Submodule Λ M) : Prop :=
  L.Sheaf X z M N ∧ ∀ g, |g - a| ≤ n → rlen Λ (N g) ≤ s ∧ L.degreeDefect X M N g ≤ δ

structure Curved (ν : ∀ M : G.Mod Λ (L.integral X), (ℤ → Submodule Λ M) → ℝ) (a : ℤ) (n : ℕ) (C ε : ℝ) : Prop where
  bounded {s δ M N} : L.Within X z a n s δ M N → |ν M N| ≤ C * s
  adds {s δ M N} {M' : G.Mod Λ _} {f} : L.Within X z a n s δ M N → M.Hom M' f → M.Linear M'.toValue f → L.Within X z a n s δ M (N · ⊓ f.ker) →
    (L.Within X z a n s δ M' fun g => (N g).map f) → |ν M N - ν M (N · ⊓ f.ker) - ν M' fun g => (N g).map f| ≤ C * δ + ε * s

variable {L X z} {M M' : G.Mod Λ (L.integral X)} {N : ℤ → Submodule Λ M} {f : M →ₗ[Λ] M'} {a : ℤ} {n : ℕ} {s δ C ε : ℝ}

theorem Sheaf.twist (h : L.Sheaf X z M N) (b) : L.Sheaf X z M fun g => N (g + b) := ⟨fun _ => h.fine _, fun a n => add_right_comm a b n ▸ h.maps _ n⟩

theorem Sheaf.map [Central z] (h : L.Sheaf X z M N) (hom : M.Hom M' f) (lin : M.Linear M'.toValue f) : L.Sheaf X z M' fun g => (N g).map f :=
  ⟨fun g => have := (h.fine g).fin; ⟨fun x _ ⟨q, m, e⟩ => ⟨_, (h.fine g).whole x q m, e ▸ lin x q⟩, fun _ ⟨q, m, e⟩ => by rw [← e, ← lin, (h.fine g).kill q m, map_zero], inferInstance⟩,
    fun a n _ _ _ k _ ⟨q, m, e⟩ => ⟨_, h.maps a n k q m, e ▸ hom.act ⟨n, le_rfl⟩ k q⟩⟩

theorem Sheaf.degreeDefect_map (h : L.Sheaf X z M N) (hom : M.Hom M' f) (i : Injective f) (g) : L.degreeDefect X M' (fun g => (N g).map f) g = L.degreeDefect X M N g :=
  have := fun g => (h.fine g).fin
  defect_map₃ h.axes f (fun _ _ _ => (map_eq_zero_iff f i).1) (fun j => hom.smul (L.has_axis X j)) g

theorem Curved.iso [Central z] {ν} (t : L.Curved (Λ := Λ) X z ν a n C ε) (h : L.Within X z a n s δ M N) (hom : M.Hom M' f) (lin : M.Linear M'.toValue f) (i : Injective f) :
    (L.Within X z a n s δ M' fun g => (N g).map f) ∧ |ν M N - ν M' fun g => (N g).map f| ≤ C * δ + ε * s := by
  have := fun g => (h.1.fine g).fin
  have k : L.Within X z a n s δ M' _ := ⟨h.1.map hom lin, by simpa only [h.1.degreeDefect_map hom i, realLength_map f i] using h.2⟩
  have b : L.Within X z a n 0 0 M fun _ => ⊥ := ⟨⟨fun _ => ⟨whole_bot, by simp, ⟨by simp⟩⟩, by simp +contextual [Mod.Maps]⟩, fun g _ => by
    rw [degreeDefect, koszulHomologyLength₄, chains, Submodule.pi_univ_bot, Submodule.map_bot]; simp [rlen]⟩
  have x := t.adds h hom lin
  simp only [LinearMap.ker_eq_bot.2 i, inf_bot_eq, abs_nonpos_iff.1 ((t.bounded b).trans_eq (mul_zero C)), sub_zero] at x
  exact ⟨k, x ⟨b.1, fun g l => ⟨(b.2 g l).1.trans (realLength_nonneg.trans (h.2 g l).1), (b.2 g l).2.trans (h.1.axes.nonneg.trans (h.2 g l).2)⟩⟩ k⟩

theorem Curved.mono {ν η} (t : L.Curved (Λ := Λ) X z ν a n C ε) (l : ε ≤ η) : L.Curved X z ν a n C η :=
  ⟨t.bounded, fun w h b c d => (t.adds w h b c d).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right l (realLength_nonneg.trans (w.2 a (by simp)).1)))⟩

variable (X) in
theorem eventually_rlen_top_le (c : ℚ) : ∀ᶠ C : ℝ in atTop, ∀ {G : Local A} (L : Layout T G) {z : G.O} {Λ : Type} [Ring Λ] [BigLength Λ] {Q : G.Value Λ} {N},
    Q.Fine z N → rlen Λ (L.top X Q N c) ≤ C * rlen Λ N := have ⟨C, k⟩ := exists_based X c; (eventually_ge_atTop C).mono fun _ le _ L _ _ _ _ _ _ f =>
  have ⟨_, b, l⟩ := k L
  have ⟨_, m, _, k⟩ := b.exists_ratio L.card_pos l
  (k f).2.trans_le (mul_le_mul_of_nonneg_right (m.2.trans le) realLength_nonneg)

variable (X) in
theorem eventually_flaw_pi_top_nonpos : ∀ᶠ a : ℤ in atTop, ∀ {G : Local A} (L : Layout T G) {z : G.O} [Central z] {Λ : Type} [Ring Λ] [BigLength Λ] {Q : G.Value Λ} {N} (α : Type) [Fintype α],
    Q.Fine z N → L.degreeDefect X ((L.sec X Q).pi α) (fun g => .pi .univ fun _ => L.top X Q N g) a ≤ 0 := (eventually_exact X).mono fun a h G L z _ Λ _ _ Q N α _ f => by
  have := fun c => (fine_top (L := L) (X := X) f c).fin
  refine (dfc_pi_le_sum (x := L.axes X (L.sec X Q)) (d := fun _ => 1) (g := a) fun (_ : α) (g : ℤ) => L.top X Q N g).trans (sum_nonpos fun _ _ => ?_)
  refine (Axes.dfc_eq_zero_of_koszul_exact (N := fun g : ℤ => L.top X Q N g) (g := a) (axes_of_maps (M := L.sec X Q) (L.adm_whole X 1) fun a => ?_) (h L Q N f.whole.stable)).le
  simpa only [between_add, Int.cast_add] using maps_top (L := L) (X := X) f.whole.stable a (a + (1 : ℤ))

end Layout

theorem eventually_near {I : Type} {l : Filter I} {P : ℤ → I → Prop} {a : ℤ} {n : ℕ} (h : ∀ g, |g - a| ≤ n → ∀ᶠ i in l, P g i) : ∀ᶠ i in l, ∀ g, |g - a| ≤ n → P g i :=
  ((Icc (a - n) (a + n)).eventually_all (p := P) |>.2 fun g m => h g (by grind)).mono fun _ k g m => k g (by grind)

variable (Z : Variety A) [e : Embedded Z (Weil.curve.blocks false)] [Jets.Base Z]

local notation "𝕃" v:max => Layout.fixed (Place.toLocal v) (Weil.curve.blocks false)

def Place.Odd (v : Place A) {Λ : Type} [Ring Λ] [BigLength Λ] (ν : ∀ M : v.Fixed Λ Z, (ℤ → Submodule Λ M) → ℝ) (a : ℤ) (n : ℕ) (C ε : ℝ) : Prop :=
  (𝕃 v).Curved Z v.π ν a n C ε ∧ ∀ (m : Fin 2) (Q : v.Value Λ) N, Q.Fine v.π N →
    |ν ((𝕃 v).weak Z (((𝕃 v).sec Z Q).pi Unit) 1) fun g => .pi .univ fun _ => (𝕃 v).top Z Q N (g + m.1 : ℤ)| ≤ ε * rlen Λ N

set_option maxHeartbeats 800000 in
theorem exists_cubic_seq : ∃ c : ℕ, ∀ {α : Type} [Fintype α] (𝒰 : Ultrafilter ℕ) {v : ℕ → Place A} {Λ : ℕ → Type} [∀ t, Ring (Λ t)] [∀ t, BigLength (Λ t)] {ν : ∀ t, _} {a n C B} {r : ℕ → ℝ}
    {Q : ∀ t, (v t).Value (Λ t)} {N : ∀ t, _} {θ : ∀ t, _} {P : ∀ t, _}, (∀ t, 0 < r t) → 0 < C → (∀ ε > 0, ∀ᶠ t in 𝒰, (v t).Odd Z (Λ := Λ t) (ν t) a n C ε) → n + c ≤ a →
    letI M t := (𝕃 (v t)).weak Z (((𝕃 (v t)).sec Z (Q t)).pi α) (θ t)
    (∀ t, (Q t).Fine (v t).π (N t) ∧ rlen (Λ t) (N t) ≤ B * r t ∧ (𝕃 (v t)).Sheaf Z (v t).π (M t) (P t) ∧ ∀ g : ℤ, P t g ≤ .pi .univ fun _ => (𝕃 (v t)).top Z (Q t) (N t) g) →
    (∀ g ≥ a - n - c, Below 𝒰 r (fun t => (𝕃 (v t)).degreeDefect Z (M t) (P t) g) 0) → Tendsto (fun t => ν t (M t) (P t) / r t) 𝒰 (𝓝 0) := by
  obtain ⟨c, fr⟩ := eventually_atTop.1 (Layout.eventually_flaw_pi_top_nonpos Z)
  obtain ⟨y, z, H⟩ := Fibre.exists_isCubic
  refine ⟨c.toNat + Fintype.card (Fin ((Weil.curve.blocks false).width + 1)) + 2, @fun α _ 𝒰 v Λ _ _ ν a n C B r Q N θ P p C0 odd high h reg => ?_⟩
  have s t : Scalars (Λ t) (v t) (r t) := (nonempty_scalars (p t)).some
  letI x := Embedded.axes (X := cubic Weil.weierstrass) inferInstance 1
  letI Fam := Fibre.Fam x (fun t => (s t).R) 𝒰
  let f (E : Fam) (b : ℤ) t := ν t ((s t).mod Z (E.obj t)) fun g => (s t).piece Z (E.obj t) (g + b)
  have tw (E : Fam) b c : f (E.tw c) b = f E (b + c) := funext fun t => congrArg (ν t ((s t).mod Z (E.obj t))) <| funext fun g =>
    Submodule.ext fun m => add_assoc g b c ▸ SetLike.ext_iff.1 (Fibre.piece_tw x (E.obj t) (g + b) c) m
  have within (E : Fam) b σ δ (k : ∀ g, |g - a| ≤ n → E.dim (g + b) < σ) (l : ∀ g, |g - a| ≤ n → E.defect (g + b) < δ) :
      ∀ᶠ t in 𝒰, (𝕃 (v t)).Within Z (v t).π a n (σ * r t) (δ * r t) _ fun g => (s t).piece Z (E.obj t) (g + b) :=
    (eventually_near fun g m => ((E.lim_dim _).eventually_le_const (k g m)).and ((E.lim_defect _).eventually_le_const (l g m))).mono fun t k =>
      ⟨((s t).sheaf Z _ (E.fin t)).twist b, by
        simpa only [((s t).len_piece ..).2, Layout.degreeDefect, dfc_comp_add, show ∀ g, koszulHomologyLength₄ _ _ _ g = _ from (s t).flaw_piece_eq_defect_mul Z (E.obj t), mul_le_mul_iff_left₀ (p t)] using k⟩
  have large (u : ℤ → ℝ) := eventually_near (a := a) (n := n) fun g _ => eventually_gt_atTop (u g)
  have bd (E : Fam) b σ (k : ∀ g, |g - a| ≤ n → E.dim (g + b) ≤ σ) : Below 𝒰 r (|f E b ·|) (C * σ) := .of p C fun η q => by
    obtain ⟨δ, l⟩ := (large fun g => E.defect (g + b)).exists
    filter_upwards [within E b (σ + η) δ (fun g m => lt_add_of_le_of_pos (k g m) q) l, odd 1 one_pos] with t w o using (o.1.bounded w).trans_eq (by ring)
  let L (E : Fam) b := limUnder 𝒰 fun t => f E b t / r t
  have lim E b : Tendsto (fun t => f E b t / r t) 𝒰 (𝓝 (L E b)) := have ⟨σ, l⟩ := (large fun g => E.dim (g + b)).exists; (bd E b σ fun g m => (l g m).le).tendsto p
  replace tw (E : Fam) c : L (E.tw c) (-a) = L E (c - a) := by simp only [L, tw, neg_add_eq_sub]
  clear_value L
  have test : Fibre.IsTest (fun E : Fam => L E (-a) / (4 * C)) n := by
    refine ⟨@fun E σ k => ?_, @fun E F G δ sh k => ?_⟩ <;> simp only [← sub_div, abs_div, abs_of_pos (mul_pos four_pos C0), div_le_iff₀' (mul_pos four_pos C0)]
    · exact ((bd E _ σ fun g m => k _ (abs_le.1 m)).le p (lim ..)).trans (by nlinarith only [C0, (E.dim_nonneg 0).trans (k 0 (by simp))])
    obtain ⟨σ, l₁, l₂, l₃⟩ := ((large fun g => E.dim (g + -a)).and ((large fun g => F.dim (g + -a)).and (large fun g => G.dim (g + -a)))).exists
    refine Below.le (f := fun t => f F (-a) t - f E (-a) t - f G (-a) t) (.of p (2 * (C + σ)) fun η q => ?_) p (by simpa only [sub_div] using ((lim ..).sub (lim ..)).sub (lim ..))
    replace k g (m : |g - a| ≤ n) : E.defect (g + -a) < 2 * δ + η ∧ F.defect (g + -a) < 2 * δ + η ∧ G.defect (g + -a) < 2 * δ + η := by
      have := k (g + -a) (abs_le.1 m)
      refine ⟨?_, ?_, ?_⟩ <;> linarith only [this.1, this.2, q, E.defect_nonneg (g + -a), (sh.defect (g + -a)).2]
    filter_upwards [within E _ _ _ l₁ (k · · |>.1), within F _ _ _ l₂ (k · · |>.2.1), within G _ _ _ l₃ (k · · |>.2.2), odd η q] with t w₁ w₂ w₃ o
    obtain ⟨u, w, inj, ex, sur⟩ := sh t
    have i := o.1.iso w₁ ((s t).hom_map Z u) ((s t).linear_map Z u) inj
    have j := o.1.adds w₂ ((s t).hom_map Z w) ((s t).linear_map Z w)
    have e₁ g : ((s t).piece Z (E.obj t) g).map ((s t).map Z u) = (s t).piece Z (F.obj t) g ⊓ ((s t).map Z w).ker :=
      Submodule.ext fun m => (SetLike.ext_iff.1 (Fibre.map_piece x g u) m).trans (and_congr .rfl (ex m).symm)
    have e₂ g : ((s t).piece Z (F.obj t) g).map ((s t).map Z w) = (s t).piece Z (G.obj t) g := Submodule.ext fun m => (SetLike.ext_iff.1 (Fibre.map_piece_top x g sur) m :)
    simp only [e₁, e₂] at i j
    replace j := abs_le.1 (j i.1 w₃)
    replace i := abs_le.1 i.2
    exact abs_le.2 ⟨by linarith only [i.2, j.1], by linarith only [i.1, j.2]⟩
  have gives (E : Fam) {M : ∀ t, _} {P : ∀ t, _} (k : ∀ t, (s t).Gives Z (E.obj t) (M t) (P t)) {d} (l : d ≤ a - n)
      (reg : ∀ g ≥ d, Below 𝒰 r (fun t => (𝕃 (v t)).degreeDefect Z (M t) (P t) g) 0) :
      (∀ g ≥ d, E.defect g ≤ 0) ∧ ∀ b ≥ 0, Tendsto (fun t => (ν t (M t) fun g => P t (g + b)) / r t) 𝒰 (𝓝 (L E b)) := by
    choose j hom lin inj eq using k
    obtain rfl := funext₂ eq
    have df g (l : g ≥ d) : E.defect g ≤ 0 := le_of_forall_gt_imp_ge_of_dense fun η q => le_of_tendsto (E.lim_defect g) <| (reg g l η q).mono fun t => by
      simp only [((s t).sheaf Z _ (E.fin t)).degreeDefect_map (hom t) (inj t), (s t).flaw_piece_eq_defect_mul Z, mul_le_mul_iff_left₀ (p t)]; exact id
    refine ⟨df, fun b k => ?_⟩
    obtain ⟨σ, l⟩ := (large fun g => E.dim (g + b)).exists
    have : Below 𝒰 r (fun t => |f E b t - ν t (M t) fun g => ((s t).piece Z (E.obj t) (g + b)).map (j t)|) 0 := .of p (C + σ) fun η q => by
      filter_upwards [within E b σ η l fun g m => (df _ (by rw [abs_le] at m; omega)).trans_lt q, odd η q] with t w o
      exact (o.1.iso w (hom t) (lin t) (inj t)).2.trans_eq (by ring)
    have t := (lim E b).sub (this.tendsto p)
    rw [abs_nonpos_iff.1 (this.le p (this.tendsto p)), sub_zero] at t
    exact t.congr fun _ => by ring
  have affine (E : Fam) (reg : ∀ g ≥ a - n - Fintype.card (Fin ((Weil.curve.blocks false).width + 1)) - 2, E.defect g ≤ 0) (b : ℕ) : L E b = L E 0 + b * (L E 1 - L E 0) := by
    induction b using Nat.twoStepInduction with
    | more b i j =>
      have := Fibre.IsTest.affine H test (E := E) (b := a + b) fun g _ => reg g (by omega)
      simp only [tw, add_assoc, add_sub_cancel_left, ← sub_div, div_left_inj' (show 4 * C ≠ 0 by positivity)] at this
      push_cast at j ⊢; linarith only [this, i, j]
    | _ => simp
  obtain ⟨E, k⟩ := Scalars.exists_fam Z s 𝒰 (Y := cubic Weil.weierstrass) (show Bijective fun g : ℤ => g * 1 by simpa using! bijective_id) p h
  obtain ⟨df, t⟩ := gives E k (by omega) reg
  have := (Fibre.tendsto_test H test (fun V => ?_) (eventually_atTop.2 ⟨_, df⟩)).comp (tendsto_atTop_add_const_right _ a tendsto_natCast_atTop_atTop)
  · replace := this.mul_const (4 * C)
    simp only [comp_apply, tw, add_sub_cancel_right, div_mul_cancel₀ _ (show 4 * C ≠ 0 by positivity), zero_mul, affine E fun g _ => df g (by omega)] at this
    have d : L E 1 - L E 0 = 0 := by simpa [add_mul] using (this.comp (tendsto_add_atTop_nat 1)).sub this
    simpa [show L E 0 = 0 by simpa [d] using this] using t 0 le_rfl
  let _ : ∀ t, Module (s t).R (V.obj t) := V.module
  have : ∀ t, IsScalarTower Qbar (s t).R (V.obj t) := V.tower
  have fine t : ((s t).value (V.obj t)).Fine (v t).π ⊤ ∧ rlen (Λ t) (⊤ : Submodule (Λ t) ((s t).value (V.obj t))) = rlen (s t).R (V.obj t) * r t :=
    have l := (s t).len (M := (⊤ : Submodule (Λ t) ((s t).value (V.obj t)))) (M' := V.obj t) Submodule.topEquiv.toAddEquiv fun _ _ => rfl
    ⟨⟨fun _ _ => id, fun (m : V.obj t) _ => show (s t).o (v t).π • m = 0 by rw [(s t).kill, zero_smul], l.1.2 (V.fin t)⟩, l.2⟩
  obtain ⟨df, t⟩ := gives (V.free x) (fun t => (s t).gives_free (α := Unit) Z _ (V.obj t) (fine t).1.whole 1 (Pi.constAddMonoidHom ..) const_injective (fun _ _ => rfl) (fun _ _ _ => rfl)
    fun t => iff_of_true ⟨t (), rfl⟩ fun _ => trivial) (d := c) (by omega) fun g l η q => .of_forall fun t => (fr g l _ Unit (fine t).1).trans (mul_pos q (p t)).le
  obtain ⟨σ, bdd⟩ := V.bdd
  have zero (m : Fin 2) : L (V.free x) m.1 = 0 := abs_nonpos_iff.1 <| Below.le (.of p (σ + 1) fun η q => by
    filter_upwards [odd η q, bdd.eventually_le_const (lt_add_one σ)] with t o l
    exact (o.2 m _ _ (fine t).1).trans (by rw [(fine t).2]; nlinarith only [mul_pos q (p t), l])) p (t m.1 (by positivity))
  filter_upwards [eventually_ge_atTop a] with b l
  obtain ⟨b, rfl⟩ := Int.le.dest l
  refine div_eq_zero_iff.2 (.inl ((tw ..).trans ?_))
  change L (V.free x) _ = 0
  rw [add_sub_cancel_left, affine (V.free x) fun g _ => df g (by omega), show L _ 0 = 0 from zero 0, show L _ 1 = 0 from zero 1]; simp

theorem exists_cubic : ∃ c : ℕ, ∀ {α I : Type} [Fintype α] (l : Filter I) {v : I → Place A} {Λ : I → Type} [∀ t, Ring (Λ t)] [∀ t, BigLength (Λ t)] {ν : ∀ t, _} {a n C B} {r : I → ℝ}
    {Q : ∀ t, (v t).Value (Λ t)} {N : ∀ t, _} {θ : ∀ t, _} {P : ∀ t, _}, (∀ t, 0 < r t) → 0 < C → (∀ ε > 0, ∀ᶠ t in l, (v t).Odd Z (Λ := Λ t) (ν t) a n C ε) → n + c ≤ a →
    letI M t := (𝕃 (v t)).weak Z (((𝕃 (v t)).sec Z (Q t)).pi α) (θ t)
    (∀ t, (Q t).Fine (v t).π (N t) ∧ rlen (Λ t) (N t) ≤ B * r t ∧ (𝕃 (v t)).Sheaf Z (v t).π (M t) (P t) ∧ ∀ g : ℤ, P t g ≤ .pi .univ fun _ => (𝕃 (v t)).top Z (Q t) (N t) g) →
    (∀ g ≥ a - n - c, Below l r (fun t => (𝕃 (v t)).degreeDefect Z (M t) (P t) g) 0) → Tendsto (fun t => ν t (M t) (P t) / r t) l (𝓝 0) := by
  obtain ⟨c, H⟩ := exists_cubic_seq Z
  refine ⟨c, @fun α I _ l v Λ _ _ ν a n C B r Q N θ P p C0 odd high h reg => tendsto_iff_forall_eventually_mem.2 fun U m => by_contra fun bad => ?_⟩
  choose u out o k using fun k : ℕ => ((not_eventually.1 bad).and_eventually ((odd _ (Nat.one_div_pos_of_nat (n := k))).and
    ((Icc (a - n - c) k).eventually_all.2 fun g m => reg g (mem_Icc.1 m).1 _ (Nat.one_div_pos_of_nat (n := k))))).exists
  have small ε (q : 0 < ε) := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_le_const q
  refine ((H (.of atTop) (v := fun t => v (u t)) (Λ := fun t => Λ (u t)) (ν := fun t => ν (u t)) (fun t => p (u t)) C0 (fun ε q => Ultrafilter.of_le _ ?_) high (fun t => h (u t))
    fun g l ε q => Ultrafilter.of_le _ ?_).eventually_mem m).exists.elim out
  · filter_upwards [small ε q] with t l
    exact ⟨(o t).1.mono l, fun m Q N f => ((o t).2 m Q N f).trans (mul_le_mul_of_nonneg_right l realLength_nonneg)⟩
  · filter_upwards [small ε q, tendsto_natCast_atTop_atTop.eventually_ge_atTop g] with t x y using (k t g (mem_Icc.2 ⟨l, y⟩)).trans (mul_le_mul_of_nonneg_right x (p _).le)

end GaussianVarieties.Contract
