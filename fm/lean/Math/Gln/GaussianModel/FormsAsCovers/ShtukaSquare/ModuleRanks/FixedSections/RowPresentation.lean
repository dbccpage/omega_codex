import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.FixedSections.ApproximateIsomorphism
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.Models.OneFactor
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.FittingLemma
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Different.ExactFormula

noncomputable section
namespace FormsAsCovers.Blur.ModuleRanks
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Submodule FormsAsCovers.Blur.True
open GaussianFoundations.TestsBoundedBy (even odd)
open Grand.Variety (ev od lies_ev lies_range_odd_oddEmbedding disjoint_halves commute_evenEmbedding_oddEmbedding)
open scoped ENNReal NNReal
variable {R Λ ι ι' : Type} [Sections R] [Ring Λ] {G : Gauge Λ} {𝓡 𝓡₀ 𝓡' : Graded ℚ R} {N : SubquotientModule₂ ℚ R Λ} {c : R}

def Graded.HasConsts (𝓡 : Graded ℚ R) : Prop := ∀ c ∈ consts R, c ∈ 𝓡.sec 0

theorem Graded.HasConsts.mem (h : 𝓡.HasConsts) (m : c ∈ consts R) (T) : c ∈ 𝓡.sec (T - T) := sub_self T ▸ h c m

theorem Fixed.move_const (J) (m : c ∈ consts R) : move J c ∈ consts R := let ⟨g, e⟩ := exists_move_eq J c; e ▸ CField.smul_const g m

namespace SubquotientModule₂

abbrev Row (N : SubquotientModule₂ ℚ R Λ) (T : ℚ) : Type := N.part T ⧸ (N.bot T).comap (N.part T).subtype

namespace Over
variable (h : N.Over 𝓡) (k : 𝓡.HasConsts) (T : ℚ)

def partAct : consts R →+* Module.End Λ (N.part T) := .mk' {
    toFun c := (N.act T T c).restrict fun _ m => h.mem_part (k.mem c.2 T) (h.part_le m)
    map_one' := LinearMap.ext fun ξ => Subtype.ext (h.eq_of_part ξ.2)
    map_mul' a b := LinearMap.ext fun _ => Subtype.ext (h.act_act (k.mem a.2 T) (k.mem b.2 T) _).symm }
  fun a b => LinearMap.ext fun ξ => Subtype.ext (LinearMap.congr_fun (h.add (k.mem a.2 T) (k.mem b.2 T)) ξ.1)

def rowAct : consts R →+* Module.End Λ (N.Row T) := .mk' {
    toFun c := mapQ _ _ (h.partAct k T c) fun _ m => h.bot (k.mem c.2 T) _ m
    map_one' := by ext; simp
    map_mul' _ _ := by ext; simp; rfl } fun _ _ => by ext; simp; rfl

theorem range_partAct (c) : (h.partAct k T c).range.map (N.part T).subtype = (N.top T).map (N.act T T c) := le_antisymm
  (by rintro _ ⟨_, ⟨ξ, rfl⟩, rfl⟩; exact ⟨ξ, h.part_le ξ.2, rfl⟩) (by rintro _ ⟨ξ, m, rfl⟩; exact ⟨_, ⟨⟨_, ξ, m, rfl⟩, rfl⟩, h.act_one (k.mem c.2 T) ξ⟩)

theorem le_row (f : ι → consts R) (g : ι' → consts R) : G (⨆ i, (N.top T).map (N.act T T (f i))) ((⨆ i, (N.top T).map (N.act T T (g i))) ⊔ N.bot T) ≤
    G (⨆ i, (h.rowAct k T (f i)).range) (⨆ i, (h.rowAct k T (g i)).range) := by
  have e (c) : (h.rowAct k T c).range = (h.partAct k T c).range.map (mkQ _) := range_mapQ ((N.bot T).comap (N.part T).subtype) ((N.bot T).comap (N.part T).subtype)
    (h.partAct k T c) fun _ m => h.bot (k.mem c.2 T) _ m
  simp only [e, ← h.range_partAct k, ← Submodule.map_iSup]
  rw [G.map_map, G.map_left, ker_mkQ]
  exact G.anti_right (sup_le (map_le_iff_le_comap.1 le_sup_left) (comap_mono le_sup_right))

end Over
end SubquotientModule₂

theorem Fixed.len_columns {V : Type} [AddCommGroup V] [Module Λ V] (A B : Submodule Λ V) (f : ι → V →ₗ[Λ] V) (g : ι' → V →ₗ[Λ] V) :
    G (⨆ i, A.map (.pi fun _ : Unit => f i)) (⨆ i, B.map (.pi fun _ : Unit => g i)) = G (⨆ i, A.map (f i)) (⨆ i, B.map (g i)) := by
  rw [← G.map_eq (f := .pi fun _ : Unit => (.id : V →ₗ[Λ] V)) fun _ _ e => congrFun e ()]
  simp only [Submodule.map_iSup, ← map_comp]; rfl

theorem IsModel.below {K : Type} [OpField K] {d : ℕ} [NeZero d] {X : Polarised K Unit d} {ν τ 𝓡 𝓡' π} {N : SubquotientModule₂ ℚ X.Lim Λ} (m : IsModel X ν τ 𝓡' π) (h : N.Over 𝓡) (k : 𝓡.HasConsts)
    {T a b t : ℚ} (fin : N.len G T ≠ ∞) (le : t ≤ τ) {f : ι → X.Lim} {g : ι' → X.Lim} (x : ∀ i, f i ∈ 𝓡'.sec (t - a)) (y : ∀ i, g i ∈ 𝓡'.sec (t - b)) :
    G (⨆ i, (N.top T).map (N.act T T (π a t (f i)))) ((⨆ i, (N.top T).map (N.act T T (π b t (g i)))) ⊔ N.bot T) ≤
      .ofReal (ν / X.tower.v) * N.len G T * X.geometry.G (⨆ i, X.geometry.im (f i) a) (⨆ i, X.geometry.im (g i) b) := by
  have e : G (⊤ : Submodule Λ (N.Row T)) ⊥ = N.len G T := (G.top_bot_quotient _).trans (G.top_comap_subtype ..)
  have := m.len G (e ▸ fin) (h.rowAct k T) (Gen := .range fun i => (t - a, fun _ : Unit => f i)) (Rel := .range fun i => (t - b, fun _ => g i))
    (by rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩) _; exacts [x i, y i]) le
  simp only [SubquotientModule₂.span, spanOf, column, iSup_range, sub_sub_cancel, Fixed.len_columns, e] at this
  exact (h.le_row k T _ _).trans (by simpa only [Pi.top_apply, Submodule.map_top] using! this.le)

namespace Stencil
variable {k : ℕ} (P : Stencil R k) {π : ℚ → ℚ → R → consts R} (T : ℚ)

structure Fits (π : ℚ → ℚ → R → consts R) (𝓡₀ 𝓡' : Graded ℚ R) : Prop where
  rep : IsRep 𝓡' π
  needs : P.needs 𝓡₀ ⊆ 𝓡'.all
  lies {a b : ℚ} {s : R} {S : Set Site} : s ∈ 𝓡'.sec (b - a) → Lies Sᶜ s → Lies (even '' S)ᶜ (π a b s).1

theorem _root_.FormsAsCovers.Blur.ModuleRanks.IsModel.off {K : Type} [OpField K] {d : ℕ} [NeZero d] {X : Polarised K Unit d} {ν τ 𝓡 π} (m : IsModel X ν τ 𝓡 π) {a b s S}
    (x : s ∈ 𝓡.sec (b - a)) (o : Lies Sᶜ s) : Lies (even '' S)ᶜ (π a b s).1 := (m.lies.choose_spec.2 x o).mono <| by
  rintro _ (⟨u, m, rfl⟩ | ⟨u, -, rfl⟩) ⟨v, n, e⟩
  exacts [m (even.injective e ▸ n), disjoint_halves.notMem_of_mem_left ⟨v, e⟩ ⟨u, rfl⟩]

theorem _root_.FormsAsCovers.Blur.ModuleRanks.IsModel.fits {K : Type} [OpField K] {d : ℕ} [NeZero d] {X : Polarised K Unit d} {ν τ 𝓡₀ 𝓡 π} (m : IsModel X ν τ 𝓡 π) {P : Stencil X.Lim k}
    (sub : P.needs 𝓡₀ ⊆ 𝓡.all) : P.Fits π 𝓡₀ 𝓡 := ⟨m.isRep, sub, m.off⟩

def row (π : ℚ → ℚ → R → consts R) (t : ℚ) (r : Fin k) : R := ∑ i, (π (t - P.deg r) t (od (P.q r i))).1 * P.coeff r i

def rels (N : SubquotientModule₂ ℚ R Λ) (π : ℚ → ℚ → R → consts R) (T t : ℚ) : Submodule Λ N.V := ⨆ r, (N.top (T - P.deg' r)).map (N.act (T - P.deg' r) T (P.row π t r))

variable {P}

theorem coeff_mem (sub : P.coeffs ⊆ 𝓡.all) (r i) : P.coeff r i ∈ 𝓡.sec (T - (T - P.deg' r)) := Graded.mem_sub (sub ⟨(r, i), rfl⟩) T

theorem row_mem (const : 𝓡.HasConsts) (sub : P.coeffs ⊆ 𝓡.all) (t r) : P.row π t r ∈ 𝓡.sec (T - (T - P.deg' r)) :=
  sum_mem fun i _ => Graded.mul_mem' (const.mem (π ..).2 T) (coeff_mem T sub r i)

theorem lies_coeff (r i) : Lies (even '' (odd '' .range even)) (P.coeff r i) := lies_move _ (lies_move _ (lies_ev _))

namespace Fits
variable (f : P.Fits π 𝓡₀ 𝓡')
include f

theorem mem (t r i) : od (P.q r i) ∈ 𝓡'.sec (t - (t - P.deg r)) := Graded.mem_sub (f.needs (.inr ⟨(r, i), rfl⟩)) t

theorem mem_ev {a s} (m : s ∈ 𝓡₀.sec a) : ev s ∈ 𝓡'.sec a := f.needs (.inl ⟨(a, s), m, rfl⟩)

variable (h : N.Over 𝓡) (const : 𝓡.HasConsts) (sub : P.coeffs ⊆ 𝓡.all)
include h const

theorem free : (N.pull (fun _ => T) fun a b s => (π a b (ev s)).1).Over 𝓡₀ :=
  h.pull ⟨(f.rep.comp (Graded.maps_hom (p := id) ev f.mem_ev)).map (consts R).subtype, fun _ => const.mem (π ..).2 T⟩

include sub

theorem stable : (N.pull (fun _ => T) fun a b s => (π a b (ev s)).1).Stable 𝓡₀ (P.rels N π T) := fun a b s m => by
  change P.rels N π T a ≤ (P.rels N π T b).comap _
  refine iSup_le fun r => map_le_iff_le_comap.2 fun ξ x => mem_iSup_of_mem r ⟨_, h.top (const.mem (π (a - P.deg r) (b - P.deg r) (ev s)).2 _) ξ x, ?_⟩
  have m' : ev s ∈ 𝓡'.sec (b - P.deg r - (a - P.deg r)) := by simpa using f.mem_ev m
  refine (h.act_act (row_mem T const sub b r) (const.mem (π ..).2 _) ξ).trans (.trans ?_ (h.act_act (const.mem (π ..).2 _) (row_mem T const sub a r) ξ).symm)
  simp only [row, Finset.sum_mul, Finset.mul_sum]; congr 3 with i
  rw [(Apart.commute ⟨_, lies_coeff r i, f.lies m' ((lies_ev s).mono fun _ m k => disjoint_halves.notMem_of_mem_left m (Set.image_subset_range _ _ k))⟩).right_comm,
    ← mul_assoc, ← Subring.coe_mul, ← Subring.coe_mul, ← f.rep.mul (f.mem ..) m', ← f.rep.mul (f.mem_ev m) (f.mem ..), (commute_evenEmbedding_oddEmbedding ..).eq]

theorem sheaf : (P.sheaf N π T).Over 𝓡₀ := (f.free T h const).quot (f.stable T h const sub)

end Fits

variable (P) (h : N.Over 𝓡) (const : 𝓡.HasConsts)

abbrev present : Presentation R Λ k := ⟨N.Row T, h.rowAct const T, P.deg, P.q, P.mem, fun r =>
  (((N.top (T - P.deg' r)).map (.pi fun i => N.act (T - P.deg' r) T (P.coeff r i))).comap ((N.part T).subtype.compLeft _)).map ((mkQ _).compLeft _)⟩

variable {P}

theorem IsFixed.present {A ε} (f : P.IsFixed A ε) : (P.present T h const).IsFixed A 1 ε := fun r => by simpa using f r

theorem Fits.present (f : P.Fits π 𝓡₀ 𝓡') (sub : P.coeffs ⊆ 𝓡.all) {ρ} (r : IsRank 𝓡₀ ρ) : ρ ((P.present T h const).sheaf π) = ρ (P.sheaf N π T) := by
  let B t := (N.bot T ⊔ P.rels N π T t).comap (N.part T).subtype
  let M : SubquotientModule₂ ℚ R Λ := ⟨N.part T, fun a b s => h.partAct const T (π a b (ev s)), ⊤, B⟩
  have o := f.sheaf T h const sub
  have rep := f.rep.comp (Graded.maps_hom (p := id) ev f.mem_ev)
  have m : M.Over 𝓡₀ := ⟨rep.map (h.partAct const T), SubquotientModule₂.stable_top, fun _ _ _ m _ x => o.bot m _ x⟩
  have val (t r) (c : consts R) (off : Lies (Set.range fun s => even (odd (even s)))ᶜ c.1) (ξ) :
      ∑ i, N.act T T (π (t - P.deg r) t (od (P.q r i)) * c).1 (N.act (T - P.deg' r) T (P.coeff r i) ξ) =
        N.act (T - P.deg' r) T (P.row π t r) (N.act (T - P.deg' r) (T - P.deg' r) c ξ) := by
    have mem (i) := Graded.mul_mem' (const.mem (π (t - P.deg r) t (od (P.q r i))).2 T) (coeff_mem T sub r i)
    rw [row, h.map_sum _ mem, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h.act_act (const.mem (_ * c).2 T) (coeff_mem T sub r i), h.act_act (mem i) (const.mem c.2 _), Subring.coe_mul,
      (Apart.commute ⟨_, lies_coeff r i, by simpa only [← Set.range_comp] using! off⟩).symm.right_comm]
  have rel (t) : (P.present T h const).relations π t = (B t).map (mkQ _) := by
    refine le_antisymm (iSup_le fun r => iSup₂_le fun c off => ?_) (map_le_iff_le_comap.2 ?_)
    · rintro _ ⟨_, ⟨w, ⟨ξ, x, e⟩, rfl⟩, rfl⟩
      refine ⟨∑ i, h.partAct const T (π (t - P.deg r) t (od (P.q r i)) * c) (w i), mem_sup_right (mem_iSup_of_mem r ⟨_, h.top (const.mem c.2 _) ξ x, ?_⟩), ?_⟩
      · rw [← val t r c off, map_sum]; exact Finset.sum_congr rfl fun i _ => congrArg (N.act T T _) (congrFun e i)
      rw [map_sum, LinearMap.sum_apply]; rfl
    have : P.rels N π T t ≤ (((P.present T h const).relations π t).comap (mkQ _)).map (N.part T).subtype := iSup_le fun r => by
      rintro _ ⟨ξ, x, rfl⟩
      let w i : N.part T := ⟨_, h.mem_part (coeff_mem T sub r i) x⟩
      have off : Lies (Set.range fun s => even (odd (even s)))ᶜ (1 : consts R).1 := .of_fixed smul_one
      refine ⟨∑ i, h.partAct const T (π (t - P.deg r) t (od (P.q r i)) * 1) (w i),
        mem_iSup_of_mem r (mem_iSup_of_mem 1 (mem_iSup_of_mem off ⟨_, ⟨w, ⟨ξ, x, rfl⟩, rfl⟩, by rw [map_sum, LinearMap.sum_apply]; rfl⟩)), ?_⟩
      rw [map_sum]; exact (val t r 1 off ξ).trans (h.act_one (row_mem T const sub t r) ξ)
    intro ξ x
    obtain ⟨b, i, _, j, e⟩ := mem_sup.1 x
    obtain ⟨η, y, rfl⟩ := this j
    exact mem_comap.2 (((Submodule.Quotient.eq ((N.bot T).comap (N.part T).subtype) (x := ξ) (y := η)).2
      (show ξ.1 - η ∈ N.bot T from eq_sub_of_add_eq e ▸ i)).symm.subst (motive := (· ∈ (P.present T h const).relations π t)) y)
  have o' : ((P.present T h const).sheaf π).Over 𝓡₀ := ⟨rep.map (h.rowAct const T), SubquotientModule₂.stable_top, fun a b s j ξ x => by
    obtain ⟨ξ, y, rfl⟩ := (rel a).le x; exact (rel b).ge ⟨_, m.bot j ξ y, rfl⟩⟩
  have eq {M' g} (a : M.IsHom M' 𝓡₀ g) (b : M.Onto M' g) (c : M.Into M' g) : ρ M' = ρ M := (r.onto a b).antisymm (r.iso a b c)
  refine (eq (M' := (P.present T h const).sheaf π) (g := fun _ => mkQ _) ⟨m, o', fun _ => mem_sup_left trivial, fun _ x => (rel _).ge ⟨_, x, rfl⟩,
    fun _ _ => (sub_self _).symm.subst (motive := (· ∈ _)) (zero_mem _)⟩ (fun t => by simp [M]) fun t ξ _ x => ?_).trans
    (eq (M' := P.sheaf N π T) (g := fun _ => (N.part T).subtype) ⟨m, o, fun {_ ξ} _ => mem_sup_left (h.part_le ξ.2), fun _ => id,
      fun _ _ => (sub_self _).symm.subst (motive := (· ∈ _)) (zero_mem _)⟩ (fun t => ?_) fun _ _ _ => id).symm
  · exact (comap_map_eq_self (f := mkQ _) (p := B t) (by rw [ker_mkQ]; exact comap_mono le_sup_left)).le ((rel t).le x)
  rintro _ ⟨ξ, x, rfl⟩; exact mem_sup_left ⟨⟨_, h.mem_part (const.mem (π ..).2 T) x⟩, trivial, rfl⟩

end Stencil
end FormsAsCovers.Blur.ModuleRanks
