import Gln.GaussianModel.SteinbergForms.Descent.Samples.WeightFaces
import Gln.GaussianModel.SteinbergForms.Descent.Samples.KoszulOperations
import Gln.GaussianModel.SteinbergForms.Descent.Shadows.Defs

noncomputable section

namespace SteinbergForms.Descent.Sample
open GaussianFoundations GaussianFoundations.Galois Maass SteinbergRankThree.Picard.Slices Angles Angle Angle.Form Real Finset

variable {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] {I : Type} [DecidableEq I] {C C' : CoinSiteAssignment Ω I} {A G : Cx Ω (Finset I)} {P : Class Ω} {w : Weight I}
  {F : Angle.Form I} {J S : Finset I}

theorem coins_ext (a : C.sites = C'.sites) (b : C.spare = C'.spare) (c : C.μ = C'.μ) (d : C.swap = C'.swap) : C = C' := by cases C; cases C'; congr

@[simp] theorem drop_empty : C.drop ∅ = C := by apply coins_ext <;> funext k <;> simp
@[simp] theorem drop_drop : (C.drop J).drop S = C.drop (S ∪ J) := by apply coins_ext <;> funext k <;> simp [ite_or]
@[simp] theorem unit_drop : (C.drop J).unit = C.unit := rfl
@[simp] theorem unit_map (e : SitedFieldEmbedding Ω Ω') : (C.map e).unit = C.unit := rfl
@[simp] theorem unit_copy (g) : (C.copy g).unit = C.unit := rfl
@[simp] theorem unit_empty : C.unit ∅ = 1 := rfl
theorem unit_eq {μ : ℝ} (m : C.μ = fun _ => μ) (S) : C.unit S = μ ^ #S := by simp [CoinSiteAssignment.unit, m]
theorem unit_le_one : C.unit S ≤ 1 := prod_le_one₀ (fun k _ => (C.μ_pos k).le) fun k _ => C.μ_le k
theorem all_drop : (C.drop J).all ⊆ C.all := Set.iUnion_mono fun k => by by_cases m : k ∈ J <;> simp [m]
theorem all_copy (g) : (C.copy g).all = g '' C.all := by simp [CoinSiteAssignment.all, Set.image_iUnion, Set.image_union]
theorem agree_drop (d : Disjoint S J) : C.Agree (C.drop J) S := ⟨rfl, fun k m => by simp [disjoint_left.1 d m]⟩
theorem agree_self : C.Agree C S := ⟨rfl, by simp⟩

theorem in_cls (g : G.In (C.within P)) : G.In C.cls := fun n S => (g n S).1
theorem in_top (g : G.In C.cls) : G.In (C.within ⊤) := fun n S => ⟨g n S, trivial⟩

theorem in_drop (g : G.In (C.within P)) (J) : G.In ((C.drop J).within P) := fun n S => ⟨C.cls_le_drop J S (g n S).1, (g n S).2⟩

theorem one_eq (R : Finset I) : Weight.one R = (delta R).weight := by
  funext S; simp [Weight.one, weight, sum_ite, sdiff_eq_filter, mul_comm]

variable [Complete Ω] [IsRich Ω] [Fintype I]

variable (C) in
def cond : Conditions I (QuasiIsoClass (C.within ⊤)) := C.conditions fun _ => .top

variable (C G) in
abbrev obj : QuasiIsoClass (C.within ⊤) := cl _ G

theorem tri_obj (f : A.Hom G) (a : A.In C.cls) (g : G.In C.cls) : Triangles.Tri (obj C A) (obj C G) (obj C f.cone) := f.tri (in_top a) (in_top g)

section
variable (g : G.In C.cls)
include g

theorem h_cond (s : w.IsStable) (θ) : ((cond C).σ w).h θ (obj C G) = C.rank w θ G := C.conditions_h _ s (in_top g) θ
theorem h_at (s : F.weight.IsStable) (S θ) : ((cond C).at F S).h θ (obj C G) = C.rank (F.on S) θ G := h_cond g (stable_on s S) θ
theorem mass_cond (s : w.IsStable) : ((cond C).σ w).mass (obj C G) = C.mass w G := C.conditions_mass _ s (in_top g)
theorem dev_cond_eq_tails (s : w.IsStable) (θ) : dev ((cond C).σ w) θ (obj C G) = C.tails w θ G := by simp only [dev, above, below, CoinSiteAssignment.tails, h_cond g s]

theorem Z_single (S) : ((cond C).σ (.single S)).Z (obj C G) = (G.euler S / C.unit S : ℝ) := by
  rw [cond, C.conditions_Z _ (.single S) (in_top g), Fintype.sum_eq_single S] <;> simp +contextual [Weight.val, Weight.single]

theorem mass_single (S) : ((cond C).σ (.single S)).mass (obj C G) = G.size S / C.unit S := by rw [mass_cond g (.single S), CoinSiteAssignment.mass_single g]

omit g in
theorem le_size (S) : G.size S / C.unit S ≤ C.size G :=
  single_le_sum (f := fun S => G.size S / C.unit S) (fun S _ => div_nonneg (G.size_nonneg S) (C.unit_pos S).le) (mem_univ S)

theorem mass_le_size (s : w.IsStable) : ((cond C).σ w).mass (obj C G) ≤ (∑ S, (w S).1) * C.size G := by
  grw [mass_cond g s, CoinSiteAssignment.mass_le s g, sum_mul]; gcongr with S; exacts [stable_nonneg s S, le_size S]
end

theorem weight_nonneg (s : w.IsStable) : 0 ≤ ∑ S, (w S).1 := sum_nonneg fun S _ => stable_nonneg s S

theorem exists_size_le (H : F.IsBlockProduct) : ∃ M > 0, ∀ (C : CoinSiteAssignment Ω I) (G : Cx Ω (Finset I)), G.In C.cls → ∀ S ⊆ F.coins,
    G.size S / C.unit S ≤ M * ((cond C).at F ∅).mass (obj C G) :=
  H.conservative.{1}.imp fun M ⟨p, l⟩ => ⟨p, fun C G g S s => by rw [← mass_single g, at_congr _ (T := S) (by grind)]; exact l ..⟩

theorem exists_size_le_mass (H : F.IsBlockProduct) (u : F.coins = univ) : ∃ M > 0, ∀ (C : CoinSiteAssignment Ω I) (G : Cx Ω (Finset I)), G.In C.cls →
    C.size G ≤ M * ((cond C).at F ∅).mass (obj C G) :=
  let ⟨M, _, l⟩ := exists_size_le (Ω := Ω) H
  ⟨2 ^ Fintype.card I * M, by positivity, fun C G g => (sum_le_sum fun S _ => l C G g S (by simp [u])).trans (by simp [mul_assoc])⟩

theorem exists_cut (p : ∀ k, Movable (C.sites k) P) (H : F.IsBlockProduct) (g : G.In (C.within P)) (θ : ℝ) {ε : ℝ} (e : 0 < ε) :
    ∃ (A : Cx Ω (Finset I)) (f : A.Hom G), A.In (C.within P) ∧ ((cond C).at F ∅).IsCut θ ε (obj C A) (obj C G) (obj C f.cone) := by
  obtain ⟨_, _, c⟩ := (H.cuts (C.conditions p) ∅).exists_isCut (cl _ G) θ e
  obtain ⟨A, f, a, rfl, rfl⟩ := (tri_iff g).1 c.tri
  have s := stable_on H.stable ∅
  have χ {G : Cx Ω (Finset I)} (g : G.In (C.within P)) (θ) : ((C.conditions p).at F ∅).χ θ (cl _ G) = ((cond C).at F ∅).χ θ (obj C G) :=
    (C.conditions_χ p s g θ).trans (C.conditions_χ _ s (in_top (in_cls g)) θ).symm
  have Z : ((C.conditions p).at F ∅).Z (cl _ A) = ((cond C).at F ∅).Z (obj C A) :=
    (C.conditions_Z p s a).trans (C.conditions_Z _ s (in_top (in_cls a))).symm
  obtain ⟨-, c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈⟩ := c
  simp only [above, below, mass, Angles.h, lin, Z, χ a, χ g, χ (a.cone g f)] at c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈
  exact ⟨A, f, a, tri_obj f (in_cls a) (in_cls g), c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈⟩

theorem eq_of_h {X Y : Type*} [Triangles X] [Triangles Y] {σ : Angles X} {ρ : Angles Y} {E E'} {r : ℝ} (e : ∀ θ, σ.h θ E = r * ρ.h θ E') :
    σ.Z E = r * ρ.Z E' ∧ ∀ θ, σ.χ θ E = r * ρ.χ θ E' := by
  have χ : ∀ θ, σ.χ θ E = r * ρ.χ θ E' := induction_up (by filter_upwards [σ.χ_atBot E, ρ.χ_atBot E'] with _ a b; simp [a, b]) fun t k => by
    have := e t; simp only [Angles.h] at this; linarith
  have l : ∀ θ, σ.lin θ E = r * ρ.lin θ E' := induction_down (by filter_upwards [σ.χ_atTop E, ρ.χ_atTop E'] with _ a b; rw [lin, lin, ← a, ← b, χ])
    (by simp [lin_add_pi])
  exact ⟨Complex.ext (by simpa [lin] using l (π / 2)) (by simpa [lin] using l 0), χ⟩

section
variable {l : List I} {y : I → Ω.Sub Unit} (d : l.Nodup) (m : ∀ k ∈ l, k ∉ S) (r : ∀ k ∈ l, rk (y k) = C.μ k ∧ On (C.sites k) (y k)) (g : G.In C.cls)
include d m r g

theorem deg_delta_le (n) : deg ((cond C).at (delta l.toFinset) S) (obj C G) n ≤ (G.koszul y l).h n S / C.unit (l.toFinset ∪ S) := by
  rw [deg, h_at g (stable_delta _), on_eq, ← one_eq, show S \ (delta l.toFinset).coins = S by simp [disjoint_right]; exact m]
  exact CoinSiteAssignment.rank_one_le (Q := fun _ => ∅) d m (fun k m => (r k m).1) (fun k m => On.inl (r k m).2) (by simp) (by simp [Pairwise]) g (by simp [Cx.In]) n

theorem mass_delta_le_size : ((cond C).at (delta l.toFinset) S).mass (obj C G) ≤ (G.koszul y l).size S / C.unit (l.toFinset ∪ S) :=
  mass_le_of_real (h_delta _ _ _ _) ((hasSum_size ..).div_const _) (deg_delta_le d m r g)

theorem mass_delta_le_off : ((cond C).at (delta l.toFinset) S).mass (obj C G) ≤
    deg ((cond C).at (delta l.toFinset) S) (obj C G) 0 + off (G.koszul y l) S / C.unit (l.toFinset ∪ S) :=
  mass_le_of_real (h_delta _ _ _ _) ((hasSum_ite_eq 0 _).add ((hasSum_off ..).div_const _)) fun n => by
    by_cases z : n = 0 <;> simp [z, deg_delta_le d m r g]
end

end SteinbergForms.Descent.Sample
