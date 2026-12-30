import Gln.GaussianModel.SteinbergForms.FilledFibre.AnnulusChow.Theta.FatouMean
import Gln.GaussianModel.SteinbergForms.FilledFibre.AnnulusChow.Theta.CircleGenericPoints

noncomputable section
namespace SteinbergForms.Filling.Chow
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Set
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop (IsProj Deep)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf (Setting Pt Rim)
open Stokes (gauss)
open Typical (shares)
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G I J : Type} [Group Γ] [Group G] [TopologicalSpace G]
  [MeasureTheory.MeasureSpace G] {L : Setting K (m + 1) Γ G} {θ α κ β ε N : ℝ} {Q : Problem K (m + 1) G} {c : Rim}

omit [SteinbergRankThree.Datum] in
theorem choice_along {l : Filter I} {n : I → ℕ} {X : ℕ → Type*} {p q : ∀ k, X k → Prop} (h : ∀ k, ∃ x, p k x) (k : ∀ᶠ i in l, ∃ x, p (n i) x ∧ q (n i) x) :
    ∃ x : ∀ k, X k, (∀ k, p k (x k)) ∧ ∀ᶠ i in l, q (n i) (x (n i)) := by
  choose x a b using fun k => show ∃ x, p k x ∧ ((∃ x, p k x ∧ q k x) → q k x) from
    (em (∃ x, p k x ∧ q k x)).elim (.imp fun _ h => ⟨h.1, fun _ => h.2⟩) fun c => (h k).imp fun _ h => ⟨h, c.elim⟩
  exact ⟨x, a, k.mono fun _ => b _⟩

namespace Problem

theorem Column.compl {S z} (h : Q.Column S z) (p : IsProj z) : IsProj ((1 - z) * Q.new) ∧ ((1 - z) * Q.new).rank = Q.new.rank - z.rank := by
  have i := Q.isProj.idem
  have e : z * Q.new * (z * Q.new) = z * Q.new := by rw [← mul_assoc, mul_assoc z, h.new, p.idem]
  refine ⟨⟨p.compl.deep.mul Q.isProj.deep, ?_⟩, ?_⟩ <;> rw [one_sub_mul]
  · rw [mul_sub, sub_mul, sub_mul, e, i, mul_assoc, i, ← mul_assoc, h.new, sub_self, sub_zero]
  have a := Discs.rank_sub_idem i e (by rw [← mul_assoc, h.new]) (by rw [mul_assoc, i])
  have b := Bop.rank_mul_le_left (z * Q.new) z; have c := Bop.rank_add_le (Q.new - z * Q.new) (z * Q.new)
  rw [mul_assoc, h.new, p.idem] at b; rw [sub_add_cancel] at c; linarith [Bop.rank_mul_le_left z Q.new]

theorem exists_chart [Finite J] [Nonempty J] {S} {z : J → Bop K} (col : ∀ j, Q.Column S (z j)) (cS : S.Countable) (proj : ∀ j, IsProj (z j)) (le : ∀ j, α ≤ (z j).rank)
    (p : 0 < θ) (pε : 0 < ε) : ∃ D, IsProj D ∧ Q.Column univ D ∧ D * Q.new = D ∧ α ≤ D.rank ∧ ∀ j, D.rank ≤ (z j).rank + ε ∧
      ∀ y, Q.Column univ y → Deep θ (D * y) → y.len θ ≤ ((1 - z j) * y).len θ + θ * ((z j).rank - α + ε) := by
  have cT := (cS.union Q.countable).mono (sdiff_subset (t := Q.free))
  have j₀ := Classical.arbitrary J
  obtain ⟨g, T, -, dj, og, pg, rg, H⟩ := Bop.exists_general (r := Q.new.rank - max α 0) (fun j => ((1 - z j) * Q.new).val) cT (Q.countable.mono Q.subset)
    (sub_nonneg.2 (max_le ((le j₀).trans ((col j₀).new ▸ Bop.rank_mul_le_left ..)) (Bop.rank_nonneg _))) ((sub_le_self _ le_sup_right).trans (Bop.rank_le_one _)) pε
  have on : Q.new.On Q.freeᶜ := Q.on_new.mono fun _ => And.right
  obtain ⟨e, oe, n, i, ran⟩ := Bop.exists_proj_off (Q.countable.mono Q.subset) (on_range (on.mul (og.mono (union_subset (fun _ => And.right) dj.subset_compl_left))))
  have pe : IsProj e := ⟨by simpa, i⟩
  have ce : Q.Column univ e := ⟨by rwa [← compl_eq_univ_sdiff], pe.deep,
    Bop.mul_eq_of_range_le Q.isProj.idem (by rw [ran, Bop.range_mul]; exact Lin.Map.image_mono _ le_top)⟩
  have re : e.rank ≤ Q.new.rank - α := (congrArg rk ran).trans_le ((Bop.rank_mul_le_right Q.new g).trans (by grw [rg, ← le_max_left]))
  obtain ⟨pD, rD⟩ := ce.compl pe
  refine ⟨_, pD, ⟨(Bop.On.one.sub ce.on).mul (by rwa [← compl_eq_univ_sdiff]), pD.deep, by simp [sub_mul, mul_sub, ← mul_assoc, ce.new, Q.isProj.idem]⟩,
    by rw [mul_assoc, Q.isProj.idem], by linarith, fun j => ?_⟩
  obtain ⟨pa, ra⟩ := (col j).compl (proj j)
  have A := (H j rfl (by sites) pa.deep p).len_le pg.deep ((Bop.On.one.sub ((col j).on.mono (by gcongr; simp))).mul (Q.on_new.mono (by gcongr; simp)))
    (by rw [ra, rg]; exact sub_le_sub_left (max_le (le j) (Bop.rank_nonneg _)) _) pa.deep pa.deep p.le (.refl ..) (.refl ..)
  grw [pa.len p.le, ra, mul_assoc, ← Bop.mul_eq_of_range_le i ran.ge, ← mul_assoc _ e, (Q.isProj.deep.mul (θ := 0) pg.deep).len_mul_right (θ := θ) (t := θ)] at A
  have B := (pe.len p.le).trans_le (mul_le_mul_of_nonneg_left re p.le)
  refine ⟨le_of_mul_le_mul_left (by rw [rD]; linarith [(proj j).compl.deep.len_mul_left (θ := θ) (t := θ) e, pe.len p.le]) p, fun y h d => ?_⟩
  rw [mul_assoc, h.new, one_sub_mul] at d
  have C := Bop.len_le_add θ ((1 - z j) * e * y) ((1 - z j) * y)
  rw [(((proj j).compl.deep.mul (θ := θ) d).neg.of_eq (b := (1 - z j) * e * y - (1 - z j) * y) (by noncomm_ring)).len] at C
  linarith [len_add_len_le (proj j).compl.deep h.deep e θ, Bop.len_le_add θ y (e * y), d.len]

theorem KilledColumnsShort.exists_off {V} {X : L.Listing (gauss m) V} {B D S} (h : Q.KilledColumnsShort N κ β X B θ α ε D) (col : Q.Column univ D) (cS : S.Countable) (dj : Disjoint Q.sites S) :
    ∃ D : Bop K, D.On (Q.free ∪ S)ᶜ ∧ Q.KilledColumnsShort N κ β X B θ α ε D := by
  obtain ⟨⟨R, cR, o⟩, T, -, iT, dT⟩ := And.intro D.exists_on (Stage.exists_room (Q.countable.union cS))
  rw [disjoint_union_left] at dT
  obtain ⟨g, fix, into⟩ := Limit.exists_perm_into (T := T) Q.countable cR (by rwa [dT.1.symm.sdiff_eq_left])
  have k := col.perm fix ((o.perm g).mono (into.trans (union_subset (inter_subset_right.trans dj.subset_compl_right) dT.2.subset_compl_left)))
  have inv (s i) := Equiv.Perm.inv_eq_iff_eq.2 (fix s i).symm
  refine ⟨_, k.on.mono (by grind), h.proj.perm g, k.new, by rw [← Q.on_new.fixed fun s i => fix s i.1, ← smul_mul', h.mul_new], by simpa using h.rank, fun a l => ?_⟩
  simpa using h.short (g⁻¹ • a ·) fun j => ⟨(l j).1.perm inv (((l j).1.on.perm _).mono (subset_univ _)), (l j).2.1.perm inv, by simpa using (l j).2.2.perm g⁻¹⟩

set_option maxHeartbeats 800000 in
theorem shuts {𝒰 : Ultrafilter I} [grows : Unbounded (𝒰 : Filter I)] {V : ValuedPow 𝒰 1 K} [IsScaled V] (fills : Q.Fills univ α κ) (pN : 0 ≤ N) (pβ : 0 < β) (e : 0 < ε)
    (most : Typical.Mostly L 𝒰 (gauss m) c {x | ∃ π, IsProj π ∧ π.rank ≤ α + ε ∧ Q.Pinned V N κ β ε x π}) : Q.Shuts L N κ β c α (30 * ε) := fun Y p bd freq => by
  obtain ⟨A, _, 𝒳, large, most⟩ := most Y bd
  by_contra! bad
  choose F T cT z pz cz hz using fun B : ℕ => fills.exists_family bd pN B
  let Fails (B θ : ℕ) (X : L.Listing (gauss m) {c}) := p X → ∀ D, Q.Column univ D → ¬Q.KilledColumnsShort N κ β X B θ α (30 * ε) D
  replace bad : ∃ᶠ B in atTop, ∃ᶠ θ in atTop, ∀ᶠ X in Limit.lists L _ _, Fails B θ X := bad.mono fun B h => h.mono fun θ h => h.mono fun X h i D col k =>
    let ⟨_, c, d, h⟩ := h i; let ⟨D, o, k⟩ := k.exists_off col c d; h D o k
  obtain ⟨s, top⟩ : ∃ s : ℕ → Finset (A ⊕ ℕ × ℕ), Tendsto s atTop atTop := by classical exact atTop.exists_seq_tendsto
  choose X hX fine using fun k => (freq.and_eventually ((s k).eventually_all.2 fun a _ => show ∀ᶠ X in Limit.lists L _ _,
    a.elim (X ∈ 𝒳 ·) fun q => (∀ᶠ X in Limit.lists L _ _, Fails q.1 q.2 X) → Fails q.1 q.2 X from a.rec large fun _ => eventually_imp_distrib_left.2 id)).exists
  obtain ⟨n, grow⟩ := grows.out
  replace fine (a) := ((top.comp grow).eventually_ge_atTop {a}).mono fun i l => fine (n i) a (by simpa using l)
  have mem (k j) := (hX k).2 j ((X k).point_mem j).2
  obtain ⟨π, proj, pin⟩ : ∃ π : (∀ i, (X (n i)).J) → Bop V.K, (∀ j, IsProj (π j)) ∧ ∀ᶠ j in (Weight.ulim 𝒰 fun i => shares (X (n i))).ae,
      (π j).rank ≤ α + ε ∧ Q.Pinned V N κ β ε (fun i => (X (n i)).point (j i)) (π j) := by
    obtain ⟨π, h⟩ := ((most (X <| n ·) (fun i => (hX (n i)).2) (fine <| .inl ·)).mono fun j => Subtype.exists'.1 ∘ .imp fun _ => exists_prop.2).choice
    exact ⟨(π ·), (π · |>.2), h⟩
  obtain ⟨B, bad, mean⟩ := (bad.and_eventually (eventually_mean (pt := fun i => (X (n i)).point) fills bd (.of_forall fun _ => mem _) pN pβ.le proj pin e)).exists
  obtain ⟨θ, bad, mean, pθ, big⟩ := (bad.and_eventually (mean.and (tendsto_natCast_atTop_atTop.eventually
    ((eventually_gt_atTop 0).and ((tendsto_id.const_mul_atTop pβ).eventually_ge_atTop (F B)))))).exists
  have fin {k} (f : (X k).J → ℝ) : Bdd f := Finite.exists_le _
  let Z (k j) := z B θ ((X k).point j)
  choose D pD cD new lo hD using fun k => have := (shares (X k)).nonempty
    exists_chart (z := Z k) (fun _ => cz ..) (cT B) (fun _ => pz ..) (fun j => (hz B θ _ (mem k j)).1) pθ e
  have dZ (j : ∀ i, (X (n i)).J) := isProj_lim V (limited_column (cT B) fun i => cz B θ ((X (n i)).point (j i))) fun _ => pz ..
  have mZ := mean _ (Z <| n ·) (cT B) (fun _ _ => cz ..) (.of_forall fun i j Λ k => ((hz B θ _ (mem _ j)).2 θ ⟨pθ, le_rfl⟩ Λ k).trans (by dsimp at big; linarith))
  have bdd {y : _ → Bop V.K} (d : ∀ j : ∀ i, (X (n i)).J, Deep 0 (y j)) : Bdd (y · |>.len θ) := .of_mem fun j => len_mem (d j) pθ.le
  have bZ := bdd fun j => (proj j).compl.deep.mul (θ := 0) (dZ j).deep
  have rank : ∀ᶠ i in 𝒰, shares (X (n i)) (Z (n i) · |>.len θ) ≤ θ * (α + 8 * ε) := (Weight.tendsto_ultralimit₃ (fun i => shares (X (n i)))
    (fun j => tendsto_len_limitBoundedOperator V θ (limited_column (cT B) fun i => cz B θ ((X (n i)).point (j i)))) (bdd (dZ · |>.deep))).eventually_le_const <| by
      refine (Weight.mono_ae _ (pin.mono fun j h => ?_) (bdd (dZ · |>.deep)) ((Bdd.const (θ * (α + ε))).add bZ)).trans_lt ?_
      · simpa only [one_mul] using (len_through .one (dZ j).deep (π j) θ).trans (add_le_add (by grw [one_mul, (proj j).len pθ.le, h.1]) le_rfl)
      rw [Weight.map_add, Weight.const, Weight.IsMean.mass_eq]; linarith [mul_pos e pθ]
  have long : ∀ᶠ i in 𝒰, ∃ a : (X (n i)).J → Bop K, (∀ j, Q.Column univ (a j) ∧ Q.Affords B N θ (((N + 1) * κ + β) * θ) 0 ((X (n i)).point j) (a j) ∧ Deep θ (D (n i) * a j)) ∧
      30 * ε * θ < shares _ (a · |>.len θ) := by
    filter_upwards [rank, fine (.inr (B, θ))] with i r f
    by_contra! h
    refine f bad (hX _).1 _ (cD (n i)) ⟨pD _, (cD _).new, new _, ⟨lo _, le_of_mul_le_mul_left ?_ pθ⟩, by simpa only [shares, Weight.ofFinset_apply] using h⟩
    have := (shares (X (n i))).const_le (c := θ * ((D (n i)).rank - ε)) (f := (Z (n i) · |>.len θ))
      (fun j => by rw [(pz ..).len pθ.le]; gcongr; linarith [(hD (n i) j).1]) (fin _)
    linarith [mul_pos e pθ]
  obtain ⟨a, col, long⟩ : ∃ a : ∀ k, (X k).J → Bop K, (∀ k j, Q.Column univ (a k j)) ∧ ∀ᶠ i in 𝒰, (∀ j, Q.Affords B N θ (((N + 1) * κ + β) * θ) 0 ((X (n i)).point j) (a (n i) j) ∧
      Deep θ (D (n i) * a (n i) j)) ∧ 30 * ε * θ < shares _ (a (n i) · |>.len θ) := by
    refine choice_along (n := n) (p := fun k (a : (X k).J → Bop K) => ∀ j, Q.Column univ (a j)) (q := fun k a => (∀ j, Q.Affords B N θ (((N + 1) * κ + β) * θ) 0 ((X k).point j) (a j) ∧
      Deep θ (D k * a j)) ∧ 30 * ε * θ < shares _ (a · |>.len θ)) (fun _ => ⟨0, fun _ => ⟨.zero, .zero, mul_zero _⟩⟩) (long.mono fun _ ⟨a, h, l⟩ => ⟨a, (h · |>.1), (h · |>.2), l⟩)
  choose S cS oS using fun q : Σ k, (X k).J => (a q.1 q.2).exists_on
  have ca (k j) : Q.Column (⋃ q, S q) (a k j) := ⟨((oS ⟨k, j⟩).mono (subset_iUnion ..)).inter (col k j).off, (col k j).deep, (col k j).new⟩
  have ma := mean _ (a <| n ·) (countable_iUnion cS) (fun _ _ => ca ..) (long.mono fun _ h j => (h.1 j).1)
  have da (j : ∀ i, (X (n i)).J) := integral_lim V fun i => (col _ (j i)).deep
  have ba := bdd fun j => (proj j).compl.deep.mul (θ := 0) (da j); have bb := bdd fun j => (dZ j).compl.deep.mul (θ := 0) (da j)
  have near : ∀ᶠ i in 𝒰, shares (X (n i)) (fun j => ((1 - Z (n i) j) * a (n i) j).len θ) ≤ 20 * ε * θ := (Weight.tendsto_ultralimit₃ (fun i => shares (X (n i))) (fun j => by
    have x := limited_column (𝒰 := 𝒰) (cT B) fun i => cz B θ ((X (n i)).point (j i)); have y := limited_column (𝒰 := 𝒰) (countable_iUnion cS) fun i => ca _ (j i)
    rw [← limitBoundedOperator_one V, ← limitBoundedOperator_sub V (.const 1) x, ← limitBoundedOperator_mul V (.sub (.const 1) x) y]
    exact tendsto_len_limitBoundedOperator V θ (.mul (.sub (.const 1) x) y)) bb).eventually_le_const <| by
      refine (Weight.mono_ae _ (pin.mono fun j h => ?_) bb (((Bdd.const (θ * ε)).add ba).add (bZ.add bZ))).trans_lt ?_
      · have x := len_reverse (proj j) (dZ j) θ
        have y : θ * α ≤ (limitBoundedOperator V fun i => z B θ ((X (n i)).point (j i))).len θ :=
          ge_of_tendsto' (tendsto_len_limitBoundedOperator V θ (limited_column (cT B) fun i => cz B θ ((X (n i)).point (j i))))
          fun i => (mul_le_mul_of_nonneg_left (hz B θ _ (mem _ (j i))).1 pθ.le).trans ((pz ..).len pθ.le).ge
        grw [(proj j).len pθ.le, h.1] at x; linarith [len_through (dZ j).compl.deep (da j) (π j) θ]
      rw [Weight.map_add, Weight.map_add, Weight.map_add, Weight.const, Weight.IsMean.mass_eq]; linarith [mul_pos e pθ]
  obtain ⟨i, ⟨kill, long⟩, rank, near⟩ := (long.and (rank.and near)).exists
  have := (shares (X (n i))).mono (g := fun j => ((1 - Z (n i) j) * a (n i) j).len θ + (Z (n i) j).len θ + θ * (ε - α)) (fun j =>
    ((hD _ j).2 _ (col _ j) (kill j).2).trans (by rw [(pz ..).len pθ.le]; linarith)) (fin _) (fin _)
  rw [Weight.map_add, Weight.map_add, Weight.const, Weight.IsMean.mass_eq] at this; linarith [mul_pos e pθ]

end Problem
end SteinbergForms.Filling.Chow
