import Gln.GaussianModel.SteinbergForms.Model.RationalFrames.TowerProperties.Rotations.Defs
import Gln.GaussianModel.SteinbergForms.Model.RationalFrames.TowerProperties.Rotations.JetRanks
import Gln.GaussianModel.SteinbergForms.Frames.PolynomialRates.PolynomialWidth

namespace SteinbergForms.Rotation
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Jets
open SteinbergRankThree (JetPiece)

variable {Ω : Lin} [Tensor Ω] {G : DimGroup} {P ι : Type} [MulAction G P] {X Y U Z : Ω.Sub Unit} {E E₁ E' α β β₁ φ : Cell G}

inductive Adapted (T : ι → Frame Ω G P) : Ω.Sub Unit → Prop
  | base {X : Ω.Sub Unit} : (∀ a, X ≤ (T a).space ∨ On (T a).sitesᶜ X) → Adapted T X
  | sup {X Y : Ω.Sub Unit} : Adapted T X → Adapted T Y → Adapted T (X ⊔ Y)

namespace Adapted
variable {T : ι → Frame Ω G P}

theorem split (x : Adapted T X) (a) : ∃ A B, A ≤ (T a).space ∧ On (T a).sitesᶜ B ∧ A ⊔ B = X := by
  induction x with
  | base h => exact (h a).elim (⟨_, ⊥, ·, Class.bot _, sup_bot_eq _⟩) (⟨⊥, _, bot_le, ·, bot_sup_eq _⟩)
  | sup _ _ x y =>
    obtain ⟨⟨_, _, l, o, rfl⟩, _, _, l', o', rfl⟩ := And.intro x y
    exact ⟨_, _, sup_le l l', Class.sup _ o o', sup_sup_sup_comm ..⟩

theorem space_inf (x : Adapted T X) (y : Adapted T Y) (a) : (T a).space ⊓ (X ⊔ Y) = (T a).space ⊓ X ⊔ (T a).space ⊓ Y := by
  obtain ⟨⟨_, _, l, o, rfl⟩, _, _, l', o', rfl⟩ := And.intro (x.split a) (y.split a)
  have mod {F K : Ω.Sub Unit} (l : K ≤ F) X : F ⊓ (K ⊔ X) = K ⊔ F ⊓ X := by rw [inf_comm, sup_inf_assoc_of_le _ l, inf_comm]
  rw [sup_sup_sup_comm, mod (sup_le l l'), mod l, mod l', (On.indep_compl (T a).on_space o).inf_sup (On.indep_compl (T a).on_space o'), sup_sup_sup_comm]

variable (d : Pairwise fun a b => Disjoint (T a).sites (T b).sites)
include d

theorem K (a x ψ) : Adapted T ((T a).K x ψ) := .base fun b => (eq_or_ne b a).imp (by rintro rfl; simp) fun n => On.compl (Frame.on_K ..) (d n)

theorem cut (x : Adapted T X) (a) : Adapted T ((T a).space ⊓ X) := by
  induction x with
  | base h => exact .base fun b => (eq_or_ne b a).elim (by rintro rfl; simp) fun n => (h b).imp inf_le_of_right_le (Class.inf _ (On.compl (T a).on_space (d n)))
  | sup x y h k => exact x.space_inf y a ▸ h.sup k

variable [Complete Ω]

theorem D (a b ψ) : Adapted T ((T a).D (T b) ψ) := .base fun c => by
  obtain rfl | x := eq_or_ne c a; simp
  obtain rfl | y := eq_or_ne c b; simp
  exact .inr (On.compl (Frame.on_D ..) ((d x).union_right (d y)))

theorem iInf_inf [Fintype ι] (x : Adapted T X) (y : Adapted T Y) : (⨅ a, (T a).space) ⊓ (X ⊔ Y) = (⨅ a, (T a).space) ⊓ X ⊔ (⨅ a, (T a).space) ⊓ Y := by
  rw [← Finset.inf_univ_eq_iInf]
  induction Finset.univ (α := ι) using Finset.cons_induction generalizing X Y with
  | empty => simp
  | cons a s _ ih => rw [Finset.inf_cons, inf_comm (T a).space, inf_assoc, x.space_inf y, ih (x.cut d a) (y.cut d a), inf_assoc, inf_assoc]

end Adapted

variable [Complete Ω] [IsRich Ω] {S : Variety Ω G P} {v : S.Var}

theorem jets_K_about {T T'} (m : T ∈ v.frames) (e : S.Fits T E) (m' : T' ∈ v.frames) (d : Disjoint T.sites T'.sites) (f : S.Fits T β) (f' : S.Fits T' β) {u : G}
    (s : ((Scaling.inner u⁻¹).app E).supp ⊆ S.nhd) : v.jets T E (T'.K (u • v.pt) β) = T.D T' (β.about u) ⊔ T.K v.pt E := by
  have n := v.translate_mem m u⁻¹
  have back : (Scaling.inner u).app ((Scaling.inner u⁻¹).app E) = E := by simp only [Scaling.inner_app]; ext; simp [mul_assoc]
  have k ψ : v.act u ((T.translate u⁻¹).K v.pt ψ) = T.K v.pt ((Scaling.inner u).app ψ) := by rw [v.act_K u n, Frame.K_smul, Scaling.inner_app]; rfl
  have e' : S.Fits (T.translate u⁻¹) _ := ⟨v.subset n, s, by rw [Scaling.inner_app, Cell.peak_translate, Cell.peak_about]; exact e.wide⟩
  have h := v.emb_jets n e' (v.act u).toPartialRankEmbedding (.inner u) m (by rwa [back]) k (fun c => by rwa [← v.act_const u c] at c)
    (fun d => ⟨v.act.mem u d.1, (v.act u).on d.1 d.2⟩) (v.dom_K m' d β)
  have c := v.const_D n m' d (f.translate _) f'
  change v.act u _ = v.jets _ _ (v.act u _) at h
  rwa [v.jets_K n e' m' d (f.translate _) f', (v.act u).map_sup (v.const_le c) (v.field_K n _), k, back, v.act_const u c, v.act_K u m',
    Frame.D_translate_left, inv_inv, eq_comm] at h

variable {T : Fin 4 → Frame Ω G P} {Q : Finset G} {R : Set Site} {n ε : ℝ}

variable (v T R U Z) in
structure Placed : Prop where
  mem (a) : T a ∈ v.frames
  apart : Pairwise fun a b => Disjoint (T a).sites (T b).sites
  sites : (T 1).sites ⊆ R ∧ (T 2).sites ⊆ R ∧ Disjoint (T 0).sites R ∧ Disjoint (T 3).sites R
  on : On R U ∧ On Rᶜ Z ∧ On (T 0).sitesᶜ Z
  le : U ≤ (T 1).space ⊓ (T 2).space ∧ Z ≤ (T 3).space

namespace Placed
variable (p : Placed U Z v T R) (fα : ∀ a, S.Fits (T a) α)
include p

theorem exc_iInf_inf_sup_eq (k : Adapted T Y) (l : X ≤ ⨅ a, (T a).space) :
    exc X ((⨅ a, (T a).space) ⊓ Z ⊔ (⨅ a, (T a).space) ⊓ (T 0).D (T 3) α ⊔ Y) = exc X (Z ⊔ (T 0).D (T 3) α ⊔ Y) := by
  obtain ⟨-, d, ⟨_, _, -⟩, ⟨-, _, o⟩, -, le⟩ := p
  have z : Adapted T Z := .base fun | 0 => .inr o | 1 => .inr (by sites) | 2 => .inr (by sites) | 3 => .inl le
  refine le_antisymm ?_ (excess_mono₃ le_rfl (sup_le_sup_right (sup_le_sup inf_le_right inf_le_right) _))
  rw [← excess_inf_of_le₅ (B := Z ⊔ _ ⊔ Y) l, inf_comm (_ ⊔ _), (z.sup (.D d ..)).iInf_inf d k, z.iInf_inf d (.D d ..)]
  exact excess_mono₃ le_rfl (sup_le_sup_left inf_le_right _)

theorem excess_relations (k : Adapted T Y) : exc ((⨅ a, (T a).space) ⊓ Z ⊔ (⨅ a, (T a).space) ⊓ (T 0).D (T 3) α) Y =
    exc (⨅ a, (T a).space) Y - exc (⨅ a, (T a).space) (Z ⊔ (T 0).D (T 3) α ⊔ Y) := by
  rw [← p.exc_iInf_inf_sup_eq k le_rfl, excess_sup_eq_sub₄, (sup_eq_left (a := ⨅ a, (T a).space)).2 (sup_le inf_le_left inf_le_left), sub_sub_cancel]

include fα

theorem excess_eq_unit_mul_area_mul_sizeOn (f : S.Fits (T 0) E) : exc ((T 3).space ⊓ (T 0).space) (Z ⊔ (T 0).D (T 3) α ⊔ (T 0).K v.pt E) =
    (T 0).unit * E.area * v.sizeOn E ⟨(T 3).space, Z, (T 3).K v.pt α⟩ := by
  have d := @p.apart 0 3 nofun
  rw [← v.excess_eq_sizeOn (p.mem 0) f (v.field_K (p.mem 3) _) ⟨On.compl (T 3).on_space d, p.on.2.2, On.compl (Frame.on_K ..) d⟩,
    v.jets_K (p.mem 0) f (p.mem 3) d (fα 0) (fα 3), sup_assoc]

theorem first (f : S.Fits (T 0) E) (fβ : ∀ a, S.Fits (T a) β) :
    exc ((⨅ a, (T a).space) ⊓ Z ⊔ (⨅ a, (T a).space) ⊓ (T 0).D (T 3) α) ((T 0).K v.pt E ⊔ (T 1).K v.pt β ⊔ (T 2).K v.pt β) =
      (T 1).unit * β.area * ((T 2).unit * β.area) * ((T 0).unit * E.area) * (rk (T 3).space - v.sizeOn E ⟨(T 3).space, Z, (T 3).K v.pt α⟩) := by
  have ⟨_, d, ⟨_, _, _, _⟩, ⟨_, _, _⟩, _⟩ := p
  have pad {B : Ω.Sub Unit} (o : On Rᶜ B) : exc (⨅ a, (T a).space) (B ⊔ ((T 1).K v.pt β ⊔ (T 2).K v.pt β)) =
      (T 1).unit * β.area * ((T 2).unit * β.area) * exc ((T 3).space ⊓ (T 0).space) B := by
    rw [iInf_eq_four, sup_comm, Maass.excess_inf_sup_of_on_compl₂ (by sites [(T 1).on_space, (T 2).on_space]) (by sites [(T 1).on_K v.pt β, (T 2).on_K v.pt β])
      (by sites [(T 3).on_space, (T 0).on_space]) o, Maass.excess_inf_sup_of_on_compl₂ (T 1).on_space (Frame.on_K ..) (On.compl (T 2).on_space (d (by decide)))
      (On.compl (Frame.on_K ..) (d (by decide))), S.exc_K (fβ 1), S.exc_K (fβ 2)]
  have root := Maass.excess_inf_sup_of_on_compl₂ (T 3).on_space (Class.bot _) (On.compl (T 0).on_space (d (by decide))) (On.compl ((T 0).on_K v.pt E) (d (by decide)))
  have := (T 0).on_K v.pt E
  rw [bot_sup_eq, excess_bot₂, S.exc_K f] at root
  rw [p.excess_relations (.sup (.sup (.K d ..) (.K d ..)) (.K d ..)), sup_assoc ((T 0).K ..), ← sup_assoc (Z ⊔ _), pad (by sites),
    pad (by sites [(T 0).on_D (T 3) α]), p.excess_eq_unit_mul_area_mul_sizeOn fα f, root]; ring

theorem second (f : S.Fits (T 0) E) (f' : S.Fits (T 0) E') :
    exc U ((T 1).K v.pt β ⊔ (T 2).K v.pt φ) * ((T 0).unit * E.area * v.sizeOn E ⟨(T 3).space, Z, (T 3).K v.pt α⟩ -
      (T 0).unit * E'.area * v.sizeOn E' ⟨(T 3).space, Z, (T 3).K v.pt α⟩) ≤ exc ((⨅ a, (T a).space) ⊓ U ⊓ (T 0).K v.pt E')
        ((⨅ a, (T a).space) ⊓ Z ⊔ (⨅ a, (T a).space) ⊓ (T 0).D (T 3) α ⊔ ((T 0).K v.pt E ⊔ (T 1).K v.pt β ⊔ (T 2).K v.pt φ)) := by
  rw [← p.excess_eq_unit_mul_area_mul_sizeOn fα f, ← p.excess_eq_unit_mul_area_mul_sizeOn fα f']
  obtain ⟨-, -, ⟨_, _, _, _⟩, ⟨o, _, _⟩, lU, lZ⟩ := p
  refine (mul_le_mul_of_nonneg_left (c := exc ((T 0).K v.pt E' ⊓ (T 3).space) (Z ⊔ (T 0).D (T 3) α ⊔ (T 0).K v.pt E)) ?_ (exc_nonneg ..)).trans ?_
  · rw [sub_le_iff_le_add', ← excess_inf_of_le₅ (B := _ ⊔ (T 0).K _ E') inf_le_left, sup_inf_assoc_of_le _ (sup_le lZ (Frame.D_le_right ..)),
      ← excess_sup_self₈ ((T 0).K _ E' ⊓ _)]
    exact (excess_triangle₄ ..).trans (add_le_add le_rfl (excess_mono₃ (sup_le (le_sup_of_le_right le_sup_left) le_sup_left) le_rfl))
  rw [← Maass.excess_inf_sup_of_on_compl₂ o (by sites [(T 1).on_K v.pt β, (T 2).on_K v.pt φ]) (by sites [(T 3).on_space, (T 0).on_K v.pt E'])
    (by sites [(T 0).on_D (T 3) α, (T 0).on_K v.pt E]), iInf_eq_four]
  have k := (T 0).K_le v.pt E'
  clear * - k lU
  apply excess_mono₃ <;> order

theorem third (f : S.Fits (T 0) E) (z : E ≠ 0) (fβ : ∀ a, S.Fits (T a) β) {u : G} (s : ((Scaling.inner u⁻¹).app E).supp ⊆ S.nhd) :
    letI N := ⨅ a, (T a).space
    letI q : JetPiece Ω := ⟨(T 3).space, Z, (T 3).K v.pt α⟩
    exc (N ⊓ U ⊔ (N ⊓ Z ⊔ N ⊓ (T 0).D (T 3) α)) (N ⊓ (T 0).K v.pt E ⊔ N ⊓ (T 1).K v.pt (β.about u) ⊔ N ⊓ (T 0).D (T 2) (β.about u)) = (T 0).unit * E.area *
      ((T 1).unit * β.area * ((T 2).unit * β.area) * (rk (T 3).space - v.sizeOn E q) + v.sizeOn E (v.equation (T 1) (T 2) β U u u * q)) := by
  have ⟨m, d, ⟨_, _, _, _⟩, ⟨_, _, _⟩, l, _⟩ := p
  have k := Adapted.K d; have a := ((k 0 v.pt E).sup (k 1 (u • v.pt) β)).sup (.D d 0 2 (β.about u))
  rw [← (k ..).iInf_inf d (k ..), ← ((k ..).sup (k ..)).iInf_inf d (.D d ..), inf_comm _ (_ ⊔ _), excess_inf_of_le₅ (by simp only [sup_le_iff, inf_le_left, and_self]),
    ← Frame.K_smul, ← eq_sub_iff_add_eq.1 (excess_sup_eq_sub₄ ..), p.exc_iInf_inf_sup_eq a inf_le_left, p.excess_relations a, iInf_eq_four]
  have fK : v.field ((T 2).K (u • v.pt) β) := (T 2).K_smul .. ▸ v.field_K (m 2) _
  have := (T 1).on_K (u • v.pt) β; have := (T 2).on_K (u • v.pt) β; have := (T 1).on_space; have := (T 2).on_space
  have size (X) (x : On R X) (q : JetPiece Ω) (k : v.field q.ker) (o : q.In (On (T 0).sitesᶜ)) : (T 0).unit * E.area * v.sizeOn E (v.equation (T 1) (T 2) β X u u * q) =
      exc (X ⊓ q.src ⊓ (T 0).space) ((T 1).K (u • v.pt) β ⊔ q.rel ⊔ ((T 0).D (T 2) (β.about u) ⊔ (T 0).K v.pt E ⊔ v.jets (T 0) E q.ker)) := by
    rw [← jets_K_about (m 0) f (m 2) (d (by decide)) (fβ 0) (fβ 2) s, ← v.jets_sup (m 0) f ⟨fK, by sites⟩ ⟨k, o.ker⟩]
    exact (v.excess_eq_sizeOn (m 0) f (Class.sup _ fK k) (.mul (by constructor <;> dsimp [Variety.Var.equation] <;> sites) o)).symm
  have free (q : JetPiece Ω) (k : v.field q.ker) (o : q.In (On Rᶜ)) :
      v.sizeOn E (v.equation (T 1) (T 2) β ((T 1).space ⊓ (T 2).space) u u * q) = v.sizeOn E q * ((T 1).unit * β.area) * ((T 2).unit * β.area) := by
    have ⟨_, _, _⟩ := o; have : Disjoint (T 1).sites (T 2).sites := d (by decide)
    rw [← S.exc_K (fβ 1) (u • v.pt), ← S.exc_K (fβ 2) (u • v.pt), ← v.sizeOn_mul_rel (f.isCell z) k o (by sites) (by sites),
      ← v.sizeOn_mul_ker (R := (T 2).sitesᶜ) (f.isCell z) (by simpa) (v.const_space (m 2)) fK (by constructor <;> dsimp <;> sites) (by sites) (by sites)]
    congr 1; clear * -; apply SteinbergRankThree.JetPiece.ext <;> dsimp [Variety.Var.equation] <;> order
  have := (T 3).on_K v.pt α; have := (T 3).on_space; have d : Disjoint (T 0).sites (T 3).sites := d (by decide)
  have h (X x) := size X x ⟨(T 3).space, Z, (T 3).K v.pt α⟩ (v.field_K (m 3) α) (by constructor <;> dsimp <;> sites)
  have h₁ := h U ‹_›; have h₂ := h ((T 1).space ⊓ (T 2).space) (by sites)
  have h₃ := size ((T 1).space ⊓ (T 2).space) (by sites) ⟨(T 3).space, ⊥, ⊥⟩ (Class.bot _) (by constructor <;> dsimp <;> sites)
  rw [free _ (v.field_K (m 3) α) (by constructor <;> dsimp <;> sites)] at h₂
  rw [free _ (Class.bot _) (by constructor <;> dsimp <;> sites), Variety.Var.sizeOn] at h₃
  simp only [v.jets_K (m 0) f (m 3) d (fα 0) (fα 3), v.jets_bot (m 0) f, v.acts_const_right (f.isCell z) (Class.bot _), sup_bot_eq, excess_bot₂, rk_bot,
    pow_unit] at h₁ h₂ h₃
  refine .trans ?_ (congr($h₁ + ($h₃ - $h₂)).symm.trans (by ring))
  clear * - l
  refine congr(exc $(?_) $(?_) + (exc $(?_) $(?_) - exc $(?_) $(?_))) <;> order

end Placed

end SteinbergForms.Rotation
