import Gln.GaussianModel.RankTwo.Lift.NearModule.Series.Defs
import Gln.GaussianModel.RankTwo.Square.Reciprocity.Basic
import Gln.GaussianModel.RankTwo.Square.ModerateSize.SizeBounds

noncomputable section
namespace RankTwoForms.Lift.Near
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Planes Square Filter Topology Lin.Sub Heights Real

variable {τ : Scale} {L Ω E : Lin} [World L] [Sheaves L] [Places L] [HasCopies L] {W : AllFields τ L} {Θ : Integers.Theta L} {Q : Square Θ}
  [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {Y : Coordinate W} {R : S.Realises Y} {j : SitedFieldEmbedding S.const.lin E}
  (𝒢 : Heights.Ground Q R j) {ι κ : Type} [Finite ι] [Finite κ] {T : Set Site}

def Stands (A : Posn → L.Sub ι) (X : E.Sub ι) : Prop := Q.IsFn₂ A ∧ 𝒢.germ (mirror Θ A) = X

theorem stands_mirror {A : Posn → L.Sub ι} (a : Q.IsFn₂ A) : Stands 𝒢 (mirror Θ A) (𝒢.germ A) := ⟨a.mirror, by rw [mirror_mirror a.mem]⟩

theorem exists_stands (X : E.Sub ι) : ∃ A, Stands 𝒢 A X := let ⟨_, a, e⟩ := 𝒢.exists_germ X; ⟨_, e ▸ stands_mirror 𝒢 a⟩

variable {𝒢}

namespace Stands
variable {A B : Posn → L.Sub ι} {X Z : E.Sub ι} (h : Stands 𝒢 A X)
include h

protected theorem inf (k : Stands 𝒢 B Z) : Stands 𝒢 (fun t => A t ⊓ B t) (X ⊓ Z) :=
  ⟨h.1.inf k.1, by rw [← h.2, ← k.2, ← 𝒢.germ_inf h.1.mirror k.1.mirror]; exact congrArg _ (funext fun _ => (Θ.tr _).map_inf (h.1.mem _) (k.1.mem _))⟩

protected theorem map (f : Mat ι κ) : Stands 𝒢 (fun t => (A t).map f) (X.map f) :=
  ⟨h.1.map f, by rw [← h.2, ← 𝒢.germ_map f h.1.mirror]; exact congrArg _ (funext fun _ => (Θ.tr _).map_map f (h.1.mem _))⟩

protected theorem comap (f : Mat κ ι) : Stands 𝒢 (fun t => (A t).comap f) (X.comap f) :=
  ⟨h.1.comap f, by rw [← h.2, ← 𝒢.germ_comap f h.1.mirror]; exact congrArg _ (funext fun _ => (Θ.tr _).map_comap f (h.1.mem _))⟩

theorem copy (g) : Stands 𝒢 (fun t => perm g (A t)) (perm g X) :=
  ⟨h.1.perm g, by rw [← h.2, ← 𝒢.germ_perm g h.1.mirror]; exact congrArg _ (funext fun _ => (Θ.tr _).map_perm g (h.1.mem _))⟩

protected theorem prod {B} {Z : E.Sub κ} (k : Stands 𝒢 B Z) : Stands 𝒢 (fun t => (A t).prod (B t)) (X.prod Z) := (h.comap _).inf (k.comap _)

protected theorem right (κ) [Finite κ] : Stands 𝒢 (fun t => (A t).right κ) (X.right κ) := by
  have := Fintype.ofFinite κ
  have e {L : Lin} (X : L.Sub ι) : X.right κ = Finset.univ.inf fun k => X.comap (.pull (k, ·)) := by ext; simp
  simp only [e]
  induction (Finset.univ : Finset κ) using Finset.cons_induction with
  | empty => simpa using h.comap (0 : Mat (κ × ι) ι)
  | cons _ _ _ k => simpa using (h.comap _).inf k

theorem on (o : ∀ t, On T (A t)) : On T X := by
  obtain ⟨U, c, u⟩ := h.1.sites
  refine ⟨T ∩ U, Set.inter_subset_left, c.mono Set.inter_subset_right, fun g f => ?_⟩
  rw [← (h.copy g).2]; simpa only [On.fixed (On.inter (o _) (u _)) f] using h.2

theorem exists_off (c : T.Countable) (o : On Tᶜ X) : ∃ g, Stands 𝒢 (fun t => perm g (A t)) X ∧ ∀ t, On Tᶜ (perm g (A t)) := by
  obtain ⟨⟨U, cU, u⟩, V, l, cV, v⟩ := And.intro h.1.sites (On.exists_countable o)
  obtain ⟨g, f, d⟩ := Site.exists_move_off cV cU c (Set.subset_compl_iff_disjoint_right.1 l)
  exact ⟨g, On.fixed v f ▸ h.copy g, fun t => On.compl (On.image (u t) g) d⟩

end Stands

variable [Q.Crossings] {t : ℕ → ℝ} {X Z : ℕ → E.Sub ι}

variable (𝒢) in
def Small (C : ℕ) (H : ℝ) (X : E.Sub ι) : Prop := ∃ A, Stands 𝒢 A X ∧ ∀ η ∈ Set.Ioc 0 1, Q.Sized Θ.field η ((H / η) ^ C) A

namespace Moderate

omit [HasCopies L] in
theorem select {I : Type*} [Finite I] {X : I → ℕ → E.Sub ι} (h : ∀ i, Moderate 𝒢 t (X i)) (i : ℕ → I) : Moderate 𝒢 t fun n => X (i n) n := by
  choose A a s using h
  exact ⟨fun n => A (i n) n, ⟨(a (i 0)).tendsto, (eventually_all.2 (a · |>.isFn)).mono fun _ h => h _,
    fun ε p => (eventually_all.2 (a · |>.near ε p)).mono fun _ h => h _⟩, (eventually_all.2 s).mono fun _ h => h _⟩

omit [HasCopies L] in
theorem of_small [Q.Taylor] {C : ℕ} {H : ℕ → ℝ} (l : Tendsto t atTop atTop) (h : ∀ᶠ n in atTop, 0 ≤ H n ∧ Small 𝒢 C (H n) (X n))
    (slow : ∀ ε > 0, ∀ᶠ n in atTop, H n ≤ exp (ε * t n)) : Moderate 𝒢 t X := by
  obtain ⟨A, a⟩ := (h.mono fun _ => And.right).choice
  refine ⟨A, ⟨l, a.mono fun _ h => h.1.1.1, fun ε p => ?_⟩, a.mono fun _ => And.left⟩
  obtain ⟨δ, d, le⟩ := exists_pos_mul_lt p (2 * C)
  filter_upwards [a, h, slow δ d, (tendsto_exp_atTop.comp (l.const_mul_atTop d)).eventually_ge_atTop (min ε 1)⁻¹, l.eventually_ge_atTop 0] with n a ⟨_, _⟩ b c z
  refine ⟨A n, (a.2 (min ε 1) (by simpa)).mono (by simp) ?_, fun _ _ => by simpa using p.le⟩
  grw [div_eq_mul_inv, b, c, Function.comp_apply, ← exp_add, ← exp_nat_mul, ← le]; exact exp_le_exp.2 (by linarith)

variable [H : Q.Rationals]

theorem const (l : Tendsto t atTop atTop) (X : E.Sub ι) : Moderate 𝒢 t fun _ => X :=
  let ⟨_, a⟩ := exists_stands 𝒢 X; ⟨_, (H.out le_rfl l).fixed le_rfl le_rfl a.1.1, .of_forall fun _ => a⟩

theorem neutral (l : Tendsto t atTop atTop) (h : ∀ᶠ n in atTop, 𝒢.neutral (X n)) : Moderate 𝒢 t X := by
  obtain ⟨Z, z⟩ := (h.mono fun _ => 𝒢.neutral_iff.1).choice
  refine ⟨fun n _ => Z n, (H.out le_rfl l).const fun ε p => z.mono fun n ⟨z, _⟩ => ⟨Θ.neutral_mem z, ?_⟩, z.mono fun n ⟨z, e⟩ => ⟨.const (Θ.neutral_mem z), ?_⟩⟩
  · exact (low_self (Θ.neutral_mem z) z.1).mono p.le (z.2.trans_le (exp_pos _).le)
  · rw [← e]; exact congrArg _ (funext fun _ => Θ.tr_neutral _ z)

protected theorem inf : Moderate 𝒢 t X → Moderate 𝒢 t Z → Moderate 𝒢 t fun n => X n ⊓ Z n := fun ⟨_, a, s⟩ ⟨_, b, u⟩ =>
  ⟨_, (H.out le_rfl a.tendsto).inf a b, (s.and u).mono fun _ h => Stands.inf h.1 h.2⟩

protected theorem map (f : Mat ι κ) : Moderate 𝒢 t X → Moderate 𝒢 t fun n => (X n).map f := fun ⟨_, a, s⟩ =>
  ⟨_, (H.out le_rfl a.tendsto).map f a, s.mono fun _ h => Stands.map h f⟩

protected theorem comap (f : Mat κ ι) : Moderate 𝒢 t X → Moderate 𝒢 t fun n => (X n).comap f := fun ⟨_, a, s⟩ =>
  ⟨_, (H.out le_rfl a.tendsto).comap f a, s.mono fun _ h => Stands.comap h f⟩

theorem copy (g : ℕ → Equiv.Perm Site) : Moderate 𝒢 t X → Moderate 𝒢 t fun n => perm (g n) (X n) := fun ⟨_, a, s⟩ =>
  ⟨_, (H.out le_rfl a.tendsto).copy g a, s.mono fun _ h => Stands.copy h _⟩

variable (h : Moderate 𝒢 t X)
include h

protected theorem sup (k : Moderate 𝒢 t Z) : Moderate 𝒢 t fun n => X n ⊔ Z n := by
  simp only [Lin.Sub.sup_eq_map]; exact ((h.comap _).inf (k.comap _)).map _

protected theorem relPreimage {Ψ : ℕ → E.Sub (κ ⊕ ι)} (k : Moderate 𝒢 t Ψ) : Moderate 𝒢 t fun n => (Ψ n).relPreimage (X n) := ((h.comap _).inf k).map _

protected theorem left (κ) [Finite κ] : Moderate 𝒢 t fun n => (X n).left κ := by
  have := Fintype.ofFinite κ
  have e (X : E.Sub ι) : X.left κ = Finset.univ.inf fun k => X.comap (.pull (·, k)) := by ext; simp
  simp only [e]
  induction (Finset.univ : Finset κ) using Finset.cons_induction with
  | empty => simpa using h.comap (0 : Mat (ι × κ) ι)
  | cons _ _ _ k => simpa using (h.comap _).inf k

end Moderate
end RankTwoForms.Lift.Near
