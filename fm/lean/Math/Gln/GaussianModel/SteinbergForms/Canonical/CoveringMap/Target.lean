import Gln.GaussianModel.SteinbergForms.Canonical.CoveringMap.AlgebraicReading
import Gln.GaussianModel.SteinbergForms.Canonical.Twins.Defs

noncomputable section
namespace SteinbergForms.Canonical
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Topology Filling Lin.Sub Finset
open Cover.Lengths (Reads)
variable [SteinbergRankThree.Datum] {n k : ℕ} [n.AtLeastTwo] {I α κ : Type} [Finite κ] {𝒰 : Ultrafilter I} {K : I → Lin} [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)] {M : I → ℝ}
  {V : ValuedProd 𝒰 K M} {𝒴 : Sequence n V} {G : DimGroup} {Φ : Width →L[ℝ] Width} (L : 𝒴.Limit) {U W : Set Site} {ψ : Cell G} {D : Filling.Divisor n}
set_option linter.unusedSectionVars false

namespace Sequence

structure Limit.Family (U : Set Site) (A : ∀ i, (𝒴.Y i).Pt → (K i).Sub Unit) (B : L.Pt → V.K.Sub Unit) : Prop where
  spanning : Spanning 𝒴.Y A
  countable : U.Countable
  on (i y) : On U (A i y)
  lim (x) : (V.lim fun i => A i (L.pt x i)) = B x

namespace Limit.Family
variable {L} {A A' : ∀ i, (𝒴.Y i).Pt → (K i).Sub Unit} {B B' : L.Pt → V.K.Sub Unit}

protected theorem sup (a : L.Family U A B) (b : L.Family W A' B') (d : Disjoint U W) : L.Family (U ∪ W) (fun i y => A i y ⊔ A' i y) fun x => B x ⊔ B' x where
  spanning _ p := ((a.spanning.eventually (half_pos p)).and (b.spanning.eventually (half_pos p))).exists.imp fun _ h i => by simpa using (h.1 i).sup (h.2 i)
  countable := a.countable.union b.countable
  on _ _ := Class.sup _ (On.inl (a.on ..)) (On.inr (b.on ..))
  lim x := by have := 𝒴.countable; simpa [a.lim, b.lim] using V.lim_sup_pow d (.of_forall fun i => a.on i (L.pt x i)) (.of_forall fun i => b.on i (L.pt x i))

protected theorem finsetSup {U : α → _} {A : α → _} {B : α → _} (h : ∀ j, L.Family (U j) (A j) (B j)) (d : Pairwise fun i j => Disjoint (U i) (U j)) (s : Finset α) :
    L.Family (⋃ j ∈ s, U j) (fun i y => s.sup (A · i y)) fun x => s.sup (B · x) := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨.const fun _ => ⊥, by simp, fun _ _ => Class.bot _, fun _ => V.lim_bot⟩
  | insert j s m ih => simpa using (h j).sup ih (Set.disjoint_iUnion₂_right.2 fun _ l => d fun e => m (e ▸ l))

theorem reads (a : L.Family U A B) (d : Disjoint L.sites U) : Reads L.toFibre B (V.lim fun i => Cover.Lengths.value _ (A i)) := funext a.lim ▸ a.spanning.reads L a.countable d a.on

end Limit.Family

variable (𝒴 G Φ) in
structure Maps where
  P : I → Type
  [action (i) : MulAction G (P i)]
  X (i) : Variety (K i) G (P i)
  pt (i) : (𝒴.Y i).Pt → P i
  bound : ℝ
  nhd : Set G
  bound_eq (i) : (X i).bound = bound
  nhd_eq (i) : (X i).nhd = nhd
  dim : G.m + 1 = n
  framed (i) : ∃ F : Cover.Framed (𝒴.Y i) (X i) (pt i), ∀ w, F.width (Φ w) = w

namespace Maps
attribute [instance] action
variable (m : 𝒴.Maps G Φ) {R : Stalk V.K G L.Pt} {T : ∀ i, Frame (K i) G (m.P i)}

structure IsLim (T : ∀ i, Frame (K i) G (m.P i)) (R : Stalk V.K G L.Pt) : Prop where
  mem (i) : T i ∈ (m.X i).full.frames
  algebraic (i) : Cover.Algebraic (𝒴.Y i) (m.pt i) (T i)
  width (i) : (T i).width = R.width
  unit (i) : (T i).unit = R.unit
  sites (i) : (T i).sites ⊆ R.sites
  space : V.lim (T · |>.space) = R.space
  K (x ψ) : (V.lim fun i => (T i).K (m.pt i (L.pt x i)) ψ) = R.K x ψ

theorem exists_isLim {w r} (u : U.Countable)
    (h : ∀ i, T i ∈ (m.X i).full.frames ∧ Cover.Algebraic (𝒴.Y i) (m.pt i) (T i) ∧ (T i).width = w ∧ (T i).unit = r ∧ (T i).sites ⊆ U) :
    ∃ R, m.IsLim L T R ∧ R.width = w ∧ R.unit = r ∧ R.sites = U := by
  choose mem alg width unit sites using h
  have := 𝒴.countable
  obtain ⟨i⟩ := 𝒰.nonempty_of_mem univ_mem
  exact ⟨⟨V.lim (T · |>.space), fun x ψ => V.lim fun i => (T i).K (m.pt i (L.pt x i)) ψ, w, r, U, width i ▸ (T i).width_pos, unit i ▸ (T i).unit_pos, u,
    V.on_lim (.of_forall fun i => On.mono (T i).on_space (sites i)), fun _ _ => V.on_lim (.of_forall fun i => On.mono ((T i).on_K ..) (sites i)),
    V.rk_lim_eq (by simp [Frame.rk_space, width, unit]), fun _ _ => V.lim_le_lim (by simp), fun _ _ _ l => V.lim_le_lim fun i => (T i).K_anti _ l⟩,
    ⟨mem, alg, width, unit, sites, rfl, fun _ _ => rfl⟩, rfl, rfl, rfl⟩

abbrev stalks : Stalks V.K G L.Pt := ⟨{R | ∃ T, m.IsLim L T R}, m.bound, m.nhd⟩

structure IsRead (T : ∀ i, Frame (K i) G (m.P i)) (R : Stalk V.K G L.Pt) (φ : V.K.Map Unit (Fin (L.dim D))) : Prop extends m.IsLim L T R where
  subset : L.sites ⊆ R.sites
  jets (E) : ∃ ρ, Filling.Tends V ρ ((L.gauss.jet D E).comp φ) ∧ ∀ i, On R.sites (ρ i).graph ∧ ∀ N ψ, Cover.Algebraic (𝒴.Y i) (m.pt i) N → Disjoint (T i).sites N.sites →
    (m.X i).full.Fits (T i) ψ → (m.X i).full.Fits N ψ → (ρ i).image ((T i).D N ψ) ≤ (Cover.Lengths.value _ fun y => N.K (m.pt i y) ψ).pow _

variable {L m}

namespace IsLim
variable (h : m.IsLim L T R)
include h

theorem move (g) : m.IsLim L (fun i => (T i).move g) (R.move g) := have := 𝒴.countable
  ⟨fun i => (m.X i).full.move_mem (h.mem i) g, (h.algebraic · |>.copy g), h.width, h.unit, fun i => Set.image_mono (h.sites i), by simp [h.space], by simp [h.K]⟩

theorem fits (f : (m.stalks L).Fits R ψ) (i) : (m.X i).full.Fits (T i) ψ := ⟨h.mem i, f.small.trans (m.nhd_eq i).ge, by simpa [m.bound_eq, h.width] using f.wide⟩

theorem family (f : (m.stalks L).Fits R ψ) {χ} (l : χ ≤ ψ := by rfl) : L.Family R.sites (fun i y => (T i).K (m.pt i y) χ) (R.K · χ) :=
  ⟨spanning_K m.framed h.algebraic (fun i => (h.fits f i).mono l) (h.width · |>.le), R.countable, fun i _ => On.mono ((T i).on_K ..) (h.sites i), (h.K · χ)⟩

theorem star {N B} {χ : Fin k → Cell G} (s : (m.stalks L).IsStar R N χ) (l : ∀ j, m.IsLim L ((B : Fin k → _) j) (N j)) :
    Star (m.stalks L) R N χ (V.lim fun i => univ.sup fun j => (T i).D (B j i) (χ j)) := by
  classical
  have := 𝒴.countable
  have on (t : Finset _) (i) : On (⋃ j ∈ t, (N j).sites) (t.inf (B · i |>.space)) :=
    Class.finsetInf _ fun j k => On.mono (B j i).on_space (((l j).sites i).trans (Set.subset_iUnion₂ (s := fun j _ => (N j).sites) j k))
  have step {T R} (h : m.IsLim L T R) {t : Finset _} (d : ∀ j ∈ t, Disjoint R.sites (N j).sites) :
      (V.lim fun i => (T i).space ⊓ t.inf (B · i |>.space)) = R.space ⊓ V.lim fun i => t.inf (B · i |>.space) := by
    simpa [h.space] using V.lim_inf_pow (Set.disjoint_iUnion₂_right.2 d) (.of_forall fun i => On.mono (T i).on_space (h.sites i)) (.of_forall (on t))
  have e (t : Finset _) : (V.lim fun i => t.inf (B · i |>.space)) = t.inf (N · |>.space) := by
    induction t using Finset.induction with
    | empty => exact V.lim_top
    | insert j t k ih => simpa only [inf_insert, ih] using step (l j) (t := t) fun _ l => s.leaves fun e => k (e ▸ l)
  refine ⟨V.on_lim (.of_forall fun i => Class.finsetSup _ fun j _ => On.mono (Frame.on_D ..)
    (Set.union_subset_union (h.sites i) (Set.subset_iUnion_of_subset j ((l j).sites i)))), ?_⟩
  rw [← e, ← step h fun j _ => s.root j]
  refine V.excess_lim_le₂ (.of_forall fun i => ((m.X i).full.star_le ⟨h.mem i, by simpa [m.bound_eq, h.width] using s.wide, fun j => (l j).fits (s.fits j) i,
    fun j => (s.root j).mono (h.sites i) ((l j).sites i), fun j k e => (s.leaves e).mono ((l j).sites i) ((l k).sites i)⟩).trans_eq ?_)
  simp only [h.width, h.unit, (l _).width, (l _).unit, Variety.full_bound, m.bound_eq]

end IsLim

theorem root_fits {N} {χ : Fin k → Cell G} (s : (m.stalks L).IsStar R N χ) (j) : (m.stalks L).Fits R (χ j) :=
  let ⟨i, _⟩ := 𝒰.nonempty_of_mem univ_mem
  ⟨s.mem, (s.fits j).small, le_trans (smul_le_smul_of_nonneg_left (single_le_sum (f := (χ · |>.peak)) (fun j _ => (χ j).peak_nonneg) (mem_univ j))
    (zero_le_one.trans ((m.X i).one_le_bound.trans (m.bound_eq i).le))) s.wide⟩

namespace IsRead
variable {φ : V.K.Map Unit (Fin (L.dim D))} (h : m.IsRead L T R φ) {A : ∀ i, (𝒴.Y i).Pt → (K i).Sub Unit} {C : L.Pt → V.K.Sub Unit}
include h

theorem hasJets (a : L.Family U A C) (d : Disjoint R.sites U) {Γ : Fin k → ∀ i, (K i).Sub Unit}
    (each : ∀ j, (∃ B N ψ, m.IsLim L B N ∧ (m.stalks L).Fits R ψ ∧ (m.stalks L).Fits N ψ ∧ Disjoint R.sites N.sites ∧
      ∀ i, Γ j i = (T i).D (B i) ψ ∧ ∀ y, (B i).K (m.pt i y) ψ ≤ A i y) ∨ ∀ i, On R.sitesᶜ (Γ j i) ∧ ∀ y, Γ j i ≤ A i y) :
    HasJets φ (V.lim fun i => univ.sup (Γ · i)) C := fun E => by
  have := 𝒴.countable
  obtain ⟨ρ, t, k⟩ := h.jets E
  rw [(a.reads (d.mono_left h.subset)).value_eq, ← V.lim_pow]
  refine (t.image_le _).trans (V.lim_le_lim fun i => Lin.Map.image_le_iff.2 (Finset.sup_le fun j _ => Lin.Map.image_le_iff.1 ?_))
  have r := a.spanning.reads_term L a.countable (d.mono_left h.subset) a.on i
  have sub : (𝒴.Y i).sites ⊆ R.sites := Set.iUnion_subset_iff.1 (L.sites_eq ▸ h.subset) i
  obtain ⟨B, N, ψ, l, f, f', d, e⟩ | e := each j
  · rw [(e i).1]
    exact ((k i).2 _ _ (l.algebraic i) (d.mono (h.sites i) (l.sites i)) (h.fits f i) (l.fits f' i)).trans
      (Cover.Lengths.pow_mono (((l.algebraic i).reads (d.mono sub (l.sites i)) ψ).mono r (e i).2))
  · exact le_trans (Lin.Map.image_le_iff.2 (le_trans (by simp) (by simpa using (Twigs.preimage_sup_pow (A := ⊥) (On.indep_compl (k i).1 (e i).1) .bot_left).ge : (ρ i).preimage ⊥ ⊔ Γ j i ≤ _)))
      (Cover.Lengths.pow_mono ((Reads.const (On.mono (e i).1 (Set.compl_subset_compl.2 sub))).mono r (e i).2))

theorem root {N B} {χ : Fin k → Cell G} (s : (m.stalks L).IsStar R N χ) (l : ∀ j, m.IsLim L ((B : Fin k → _) j) (N j)) (a : L.Family U A C) (d : Disjoint R.sites U)
    (le : ∀ j i y, (B j i).K (m.pt i y) (χ j) ≤ A i y) : HasJets φ (V.lim fun i => univ.sup fun j => (T i).D (B j i) (χ j)) C :=
  h.hasJets a d fun j => .inl ⟨_, _, _, l j, root_fits s j, s.fits j, s.root j, fun i => ⟨rfl, le j i⟩⟩

end IsRead

variable (L m) in
abbrev target : Target L.toFibre where
  G := G
  P := L.Pt
  V := m.stalks L
  pt x := x
  IsPack _ R φ := ∃ T, m.IsRead L T R φ
  dim := m.dim
  bound_pos := let ⟨i, _⟩ := 𝒰.nonempty_of_mem univ_mem; one_pos.trans_le ((m.X i).one_le_bound.trans (m.bound_eq i).le)
  nhd_mem := let ⟨i, _⟩ := 𝒰.nonempty_of_mem univ_mem; mem_of_superset (m.X i).nhd_mem (m.nhd_eq i).le
  move_mem := fun ⟨_, h⟩ g => ⟨_, h.move g⟩
  exc_K {N ψ} f x := by
    have := 𝒴.countable
    obtain ⟨T, h⟩ := f.mem
    rw [excess_of_ge₂ (N.K_le ..), ← h.space, ← h.K]
    exact tendsto_nhds_unique ((V.tendsto_rk _).sub (V.tendsto_rk _)) (tendsto_const_nhds.congr fun i => by
      rw [← excess_of_ge₂ ((T i).K_le ..), (m.X i).full.exc_K (h.fits f i), h.unit])
  reads f d := let ⟨_, h⟩ := f.mem; have r := (h.family f).reads d; r.value_eq.symm ▸ r
  boxes {R _ N χ} s := by
    classical
    have := 𝒴.countable
    obtain ⟨T, h⟩ := s.mem
    choose B l using (s.fits · |>.mem)
    refine ⟨_, h.star s l, fun x α β k => ?_⟩
    have step {T R} (h : m.IsLim L T R) (α) {t : Finset _} (d : ∀ j ∈ t, Disjoint R.sites (N j).sites) :
        (V.lim fun i => (T i).K (m.pt i (L.pt x i)) α ⊔ t.sup fun j => (B j i).K (m.pt i (L.pt x i)) (β j)) =
          R.K x α ⊔ V.lim fun i => t.sup fun j => (B j i).K (m.pt i (L.pt x i)) (β j) := by
      simpa [h.K] using V.lim_sup_pow (disjoint_compl_right (a := R.sites)) (.of_forall fun i => On.mono ((T i).on_K (m.pt i (L.pt x i)) α) (h.sites i))
        (.of_forall fun i => Class.finsetSup (s := t) _ fun j k => On.mono ((B j i).on_K (m.pt i (L.pt x i)) (β j)) (((l j).sites i).trans (d j k).subset_compl_left))
    have e (t : Finset _) : (V.lim fun i => t.sup fun j => (B j i).K (m.pt i (L.pt x i)) (β j)) = t.sup fun j => (N j).K x (β j) := by
      induction t using Finset.induction with
      | empty => exact V.lim_bot
      | insert j t k ih => simpa only [sup_insert, ih] using step (l j) (β j) (t := t) fun _ l => s.leaves fun e => k (e ▸ l)
    rw [← e, ← step h α fun j _ => s.root j]
    exact V.lim_le_lim fun i => Finset.sup_le fun j m => (Frame.D_le_box _ _ _ (k j)).trans (sup_le_sup inf_le_left (le_sup_of_le m inf_le_right))
  root := fun ⟨_, h⟩ s => by
    choose B l using (s.fits · |>.mem)
    exact ⟨_, h.star s l, h.root s l (.finsetSup (fun j => (l j).family (s.fits j)) s.leaves _) (by simpa using s.root) fun j _ _ => le_sup_of_le (mem_univ j) le_rfl⟩
  both := by
    rintro D D' R R' φ φ' k N g j χ d ⟨T, h⟩ ⟨T', h'⟩ s e small far
    have := 𝒴.countable
    obtain ⟨B, l, eq⟩ : ∃ B : Fin k → _, (∀ j, m.IsLim L (B j) (N j)) ∧ B j = fun i => (T' i).move g := by
      choose B l using (s.fits · |>.mem)
      exact ⟨Function.update B j _, (Function.forall_update_iff B fun j B => m.IsLim L B (N j)).2 ⟨e ▸ h'.move g, fun _ _ => l _⟩, by simp⟩
    have a := Limit.Family.finsetSup (fun j => (l j).family (s.fits j) ((χ j).lower_le_self (d j))) s.leaves (univ.erase j)
    have fix (i) (ne : i ≠ j) (x) (m : x ∈ (N i).sites) : g⁻¹ x = x := Equiv.Perm.inv_eq_iff_eq.2 ((far i ne).1 x m).symm
    have back {U W : Set Site} : Disjoint U (⇑g⁻¹ '' W) ↔ Disjoint (g '' U) W := by rw [← Set.disjoint_image_iff g.injective]; simp
    have same (i) (ne : i ≠ j) : g '' (N i).sites = (N i).sites := Set.EqOn.image_eq_self (far i ne).1
    have apart : Disjoint R'.sites (⇑g⁻¹ '' R.sites) := back.2 (by simpa [e] using (s.root j).symm)
    have off (i) (ne : i ≠ j) : Disjoint R'.sites (N i).sites := by
      rw [← Set.disjoint_image_iff g.injective, same i ne]; simpa [e] using s.leaves ne.symm
    have f : (m.stalks L).Fits (R.move g⁻¹) (χ j).star := ⟨⟨_, h.move _⟩, small, by simpa using (root_fits s j).wide⟩
    refine ⟨_, h.star s l, h.root s l (by simpa only [e, Stalk.move_K] using a.sup ((l j).family (s.fits j)) (by simpa using fun _ ne => s.leaves ne))
      (U := (⋃ i ∈ univ.erase j, (N i).sites) ∪ (N j).sites) (by simp [s.root]) (A := fun i y => ((univ.erase j).sup fun j => (B j i).K (m.pt i y) ((χ j).lower (d j))) ⊔ (B j i).K (m.pt i y) (χ j)) fun c i y => ?_, ?_⟩
    · obtain rfl | ne := eq_or_ne c j
      exacts [le_sup_right, le_sup_of_le_left (le_sup_of_le (b := c) (by simpa) ((B c i).K_anti _ (Cell.lower_le_self ..)))]
    simp only [← V.lim_perm, GaussianFoundations.Hom.map_finsetSup, ← Frame.D_move]
    refine h'.hasJets (a.sup ((h.move g⁻¹).family f) (Set.disjoint_iUnion₂_left.2 fun i m => back.2 ((same i (ne_of_mem_erase m)).symm ▸ (s.root i).symm)))
      (.union_right (by simpa) apart) fun c => ?_
    obtain rfl | ne := eq_or_ne c j
    · exact .inl ⟨_, _, _, h.move g⁻¹, ⟨⟨_, h'.toIsLim⟩, small, by simpa [e] using (s.fits c).wide⟩, f, apart, fun i => ⟨by simp [eq], fun _ => le_sup_right⟩⟩
    refine .inr fun i => ?_
    rw [(B c i).move_eq_self fun x m => fix c ne x ((l c).sites i m)]
    exact ⟨On.mono (Frame.on_D ..) (Set.union_subset (((h.move g⁻¹).sites i).trans apart.subset_compl_left) (((l c).sites i).trans (off c ne).subset_compl_left)),
      fun y => (Frame.D_le_box _ _ (m.pt i y) (far c ne).2).trans (sup_le (inf_le_left.trans le_sup_right) (le_sup_of_le_left (le_sup_of_le (b := c) (by simpa) inf_le_right)))⟩

end SteinbergForms.Canonical.Sequence.Maps
