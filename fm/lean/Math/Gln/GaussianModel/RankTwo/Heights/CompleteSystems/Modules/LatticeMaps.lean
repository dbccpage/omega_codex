import Gln.GaussianModel.RankTwo.Heights.Frames.BalancedLatticeSections
import Gln.GaussianModel.RankTwo.Heights.LimitLinearSeries.ApproximateInclusions
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.Operators

noncomputable section
namespace RankTwoForms.Heights.Complete
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField

variable {K : Lin} [Tensor K] [ValuedField K] {P ι κ : Type} [Finite ι] [Finite κ] {γ : Weight P} {M N V : Space K P} {s : K.Map Unit ι} {k θ Θ ε Λ : ℝ}
  {J L R Z : K.Mod Unit}

theorem act_within_iff {s : K.Map κ ι} {J Z} : s.act J ≲ Z ↔ J ≲ s.submodulePreimage Z := by simp only [Within, ← act_le_iff, act_twist]

theorem len_act_eq (s : K.Map κ ι) {J Z} (w : s.act J ≲ Z) : len (s.act J) Z = len J (s.submodulePreimage Z) := by
  have := act_within_iff.1 w
  have ker : sub s.ker ≤ s.submodulePreimage Z := (le_sup_right.trans (preact_act s ⊥).ge).trans (by gcongr; simp)
  rw [← len_inf, ← act_inf_preact, len_act_act ..]
  exact len_congr_right (le_antisymm (inf_le_inf_left _ (sup_le inf_le_right ker)) (le_inf inf_le_left le_sup_left))

theorem act_smul (s : K.Map κ ι) (I : K.Mod Unit) (J) (a : Apart I J := by sites) (b : Apart I (sub s.graph) := by sites) : s.act (I • J) = I • s.act J := by
  have h {Γ} (l : Γ ≤ sub s.graph) : s.act (Γ.map .fst) = Γ.map .snd := by
    rw [Hom.map_graph] at l
    ext y; simp only [mem_act, mem_map_fst, mem_map_snd]
    exact ⟨fun ⟨x, ⟨z, r⟩, e⟩ => ⟨x, e ▸ Lin.Map.rel_graph.1 (l r) ▸ r⟩, fun ⟨x, r⟩ => ⟨x, ⟨y, r⟩, Lin.Map.rel_graph.1 (l r)⟩⟩
  have e : (sub s.graph ⊓ J.comap .fst).map .fst = J := by rw [map_inf_comap, Hom.map_graph]; simp
  rw [← e, h inf_le_left, smul_map _, smul_map _, h ((smul_le_span ..).trans (by simp))]

theorem mul_lenHull_le_pow (γ : Weight P) (ι : Type) [Finite ι] {B : P → K.Mod Unit} (u : Z ≲ᵤ B) (l : 0 ≤ Λ) :
    Nat.card ι * γ.lenHull Λ Z B ≤ γ.lenHull Λ (Z.pow ι) fun z => (B z).pow ι := by
  classical
  have := Fintype.ofFinite ι
  have all : Z.pow ι ≲ᵤ fun z => (B z).pow ι := u.imp fun t h z => by rw [Lax.map_pow]; dsimp only; gcongr; exact h z
  let π (i : ι) : Mat ι Unit := .pull fun _ => i
  have (F : Finset ι) : F.card * γ.lenHull Λ Z B + γ.lenHull Λ (Z.pow ι ⊓ F.inf fun i => Lin.Sub.ker (π i)) (fun z => (B z).pow ι) ≤
      γ.lenHull Λ (Z.pow ι) fun z => (B z).pow ι := by
    induction F using Finset.induction with
    | empty => simp
    | insert i F n ih =>
      have top : Z ≤ (Z.pow ι ⊓ F.inf fun i => Lin.Sub.ker (π i)).map (π i) := fun x m => ⟨Pi.single i (x ()),
        ⟨mem_pow.2 fun j => by rcases eq_or_ne j i with rfl | e; exacts [by simpa, by simpa [e] using zero_mem Z],
          mem_finsetInf.2 fun j e => by simp [π, funext_iff, ne_of_mem_of_not_mem e n]⟩, by simp [π, funext_iff]⟩
      rw [Finset.card_insert_of_notMem n, Finset.inf_insert, inf_left_comm]
      have le := inf_le_left (a := Z.pow ι) (b := F.inf fun i => Lin.Sub.ker (π i))
      generalize Z.pow ι ⊓ F.inf _ = Y at *
      have sum := γ.lenHull_add_quot Λ (inf_le_right (a := Lin.Sub.ker (π i)) (b := Y)) fun z => (B z).pow ι
      have : γ.lenHull Λ Z B ≤ γ.lenHull Λ Y fun z => (B z).pow ι ⊔ Lin.Sub.ker (π i) ⊓ Y := γ.le_lenHull fun J j w => by
        have a : J.map (π i) ≤ Z := map_le_iff.2 fun x m => by simpa [π, Function.comp_def] using mem_pow.1 (le (j m)) i
        refine (γ.lenHull_le Λ B a (by within [w.map (π i)])).trans (add_le_add ((len_mono_left top _ (w.map _)).trans (len_map_le _ _ _ w)) ?_)
        rw [γ.lenShare_image ..]
        exact mul_le_mul_of_nonneg_left (γ.lenShare_mono (fun z => sup_le (fun x m => by simpa [π, Function.comp_def] using mem_pow.1 m i)
          (inf_le_left.trans (comap_mono _ bot_le))) le_rfl) l
      push_cast; linarith
  simpa using (le_add_of_nonneg_right (γ.lenHull_nonneg ..)).trans (this .univ)

def pull (N : Space K P) (s : K.Map Unit ι) (l : ℝ) (z : P) : K.Mod Unit := s.submodulePreimage ((N.vanish (fun _ => l) z).pow ι)

theorem sup_pow {L : Lin} (X Y : L.Sub Unit) : (X ⊔ Y).pow ι = X.pow ι ⊔ Y.pow ι := le_antisymm (fun x m => by
  choose a ha b hb e using fun i => mem_sup.1 (mem_pow.1 m i)
  exact mem_sup.2 ⟨(a · ()), mem_pow.2 ha, (b · ()), mem_pow.2 hb, funext fun i => congrFun (e i) ()⟩) (sup_le (by gcongr; simp) (by gcongr; simp))

theorem lenShare_le_of_le (γ : Weight P) {B C : P → K.Mod Unit} (h : ∀ z, B z ≤ C z ⊔ Z) (i : J ≤ L) (z : Z ≤ L) (b : L ≲ᵤ B) (c : L ≲ᵤ C) :
    γ.lenShare B J + γ.lenShare C L ≤ γ.lenShare C J + γ.lenShare B L + γ.lenShare C Z := by
  have quot := γ.lenShare_mono (fun z => sup_le_sup_right (h z) J) (le_refl L)
  rw [γ.lenShare_quot i _, γ.lenShare_quot i _, γ.lenShare_quot z _] at quot
  linarith [γ.lenShare_quot_le C J Z]

theorem pow_vanish (N : Space K P) (m z) : (N.vanish m z).pow ι = vanish (N.lat.pow ι) (fun z => (N.kernel z).pow ι) m z := by simp [vanish_apply, sup_pow]

theorem lenShare_pull (γ : Weight P) (i : s.act J ≤ N.lat.pow ι) (l : ℝ) :
    γ.lenShare (pull N s l) J = γ.lenShare (vanish (N.lat.pow ι) (fun z => (N.kernel z).pow ι) fun _ => l) (s.act J) :=
  γ.congr fun z => by rw [pull, pow_vanish, len_act_eq s ((WithinAll.vanish (.const l) (by within)).within z)]

theorem lenShare_pow (γ : Weight P) (i : J ≤ N.lat) (l : ℝ) :
    γ.lenShare (vanish (N.lat.pow ι) (fun z => (N.kernel z).pow ι) fun _ => l) (J.pow ι) = Nat.card ι * γ.lenShare (N.vanish fun _ => l) J :=
  (γ.congr fun z => by rw [← pow_vanish, len_pow _ _ ((WithinAll.vanish (.const _) (by within)).within z)]).trans (Weight.const_mul ..)

theorem hullAt_space (n : N.Valid) : N.toSample₂.hullAt γ θ Λ = γ.lenHull Λ N.lat (N.vanish fun _ => θ) / θ := have := n.hasLim; Samp.hullAt_sampled ..

structure Maps (γ : Weight P) (M N : Space K P) (s : K.Map Unit ι) (k θ ε : ℝ) : Prop where
  valid : M.Valid
  valid' : N.Valid
  sites : N.sites ⊆ M.sites
  on_sites : On M.sites s.graph
  le : s.act M.lat ≤ N.lat.pow ι
  kernel (z) : s.image (M.kernel z) ≤ (N.kernel z).pow ι
  pos : 0 < θ
  low : γ.lenShare (pull N s k) M.lat ≤ ε * θ * M.rank
  generates : (1 - ε) * θ * M.rank + γ.lenShare (pull N s k) M.lat ≤ γ.lenShare (pull N s (k + θ)) M.lat

namespace Maps
variable (h : Maps γ M N s k θ ε)
include h

theorem withinAll (l : ℝ) : M.lat ≲ᵤ pull N s l :=
  ⟨l, fun z => act_le_iff.1 (by rw [act_twist, pow_vanish]; exact ((twist l).mono h.le).trans le_sup_left)⟩

theorem nonneg : 0 ≤ ε :=
  nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_left ((γ.lenShare_nonneg _ _ (h.withinAll k)).trans h.low) h.valid.rank_pos) h.pos

theorem mono (l : θ ≤ Θ) : Maps γ M N s k Θ ε := by
  have := h.nonneg; have := h.valid.rank_pos; have p := h.pos; have q := p.trans_le l
  refine { h with pos := q, low := h.low.trans (by gcongr), generates := ?_ }
  have c := (γ.convexOn_lenShare (N.lat.pow ι) (fun z => (N.kernel z).pow ι) (fun _ => k) (fun _ => 1) (s.act M.lat) (by within [h.le])).secant_mono
    (a := 0) trivial trivial trivial p.ne' q.ne' l
  simp only [mul_one, add_zero, sub_zero, ← lenShare_pull γ h.le] at c
  linarith [(le_div_iff₀ q).1 (((le_div_iff₀ p).2 (by linarith [h.generates]) : (1 - ε) * M.rank ≤ _).trans c)]

theorem act_lat (v : V.Valid) (d : Disjoint V.sites M.sites) : s.act (V * M).lat = V.lat • s.act M.lat := by
  have := v.lies; have := h.valid.lies; have := h.on_sites
  rw [Space.lat_mul v h.valid d, mul_eq_smul, act_smul ..]

protected theorem mul (v : V.Valid) (d : Disjoint V.sites M.sites) : Maps γ (V * M) (V * N) s k θ ε := by
  have := v.lies; have := h.valid'.lies; have := h.sites; have := h.le; have r := v.rank_pos
  have d' := d.mono_right h.sites
  have o : Lies M.sites (s.act M.lat) := by rw [act_eq_relImage]; sites [h.valid.lies, h.on_sites]
  have e : (V * N).lat.pow ι = V.lat • N.lat.pow ι := by rw [Space.lat_mul v h.valid' d', smul_pow_eq]
  have le : s.act (V * M).lat ≤ (V * N).lat.pow ι := by rw [h.act_lat v d, e]; gcongr
  have share (l) : γ.lenShare (pull (V * N) s l) (V * M).lat = V.rank * γ.lenShare (pull N s l) M.lat := by
    rw [lenShare_pull γ le, lenShare_pull γ h.le, h.act_lat v d, e]
    simpa [v.rank_eq, sup_comm, sup_pow, Weight.lenShare] using γ.lenShare_smul_vanish (S := M.sites) (A := fun z => (N.kernel z).pow ι) (fun z => by sites [h.valid'.kernel_on z])
      (fun z => On.compl (v.kernel_on z) d.symm) V.lat (N.lat.pow ι) (s.act M.lat) fun _ => l
  refine ⟨v.mul h.valid d, v.mul h.valid' d', Set.union_subset_union_right _ h.sites, On.inr h.on_sites, le, fun z => ?_, h.pos, ?_, ?_⟩
  · have := congrArg (span ·) (act_smul s (sub (V.kernel z)) ⊤ (by sites) (by sites [v.kernel_on z, h.on_sites]))
    simp at this; simpa [Lin.Map.image_sup, this, sup_pow, -sup_le_iff] using sup_le_sup inf_le_right (h.kernel z)
  all_goals simp only [share, Space.mul_rank]
  exacts [by linarith [mul_le_mul_of_nonneg_left h.low r.le], by linarith [mul_le_mul_of_nonneg_left h.generates r.le]]

theorem lenShare_twist : γ.lenShare (pull N s (k + θ)) (twist θ M.lat) = γ.lenShare (pull N s k) M.lat := by
  rw [← γ.lenShare_twist θ _ _ (h.withinAll k)]; congr; funext z; simp only [pull, ← preact_twist, pow_vanish, twist_vanish]

theorem vanish_le (z) : M.vanish (fun _ => θ) z ≤ pull N s (k + θ) z ⊔ twist θ M.lat :=
  sup_le le_sup_right (le_sup_of_le_left (act_le_iff.1 (by rw [act_sub, pow_vanish]; exact (sub.mono (h.kernel z)).trans le_sup_right)))

theorem le_share (i : J ≤ M.lat) : γ.lenShare (pull N s (k + θ)) J ≤ γ.lenShare (M.vanish fun _ => θ) J + ε * θ * M.rank := by
  have := h.withinAll (k + θ)
  refine (γ.lenShare_le_lenShare _ (le_sup_left (b := twist θ M.lat))).trans ?_
  rw [γ.lenShare_sup .., h.lenShare_twist, add_comm]; exact add_le_add (γ.lenShare_mono h.vanish_le le_rfl) h.low

variable [γ.IsMean]

theorem share_le (i : J ≤ M.lat) : γ.lenShare (M.vanish fun _ => θ) J ≤ γ.lenShare (pull N s (k + θ)) J + ε * θ * M.rank := by
  have := lenShare_le_of_le γ h.vanish_le i (twist_le _ h.pos.le) (by within_all) (h.withinAll _)
  rw [h.lenShare_twist, h.valid.lenShare_eq _ _ M.lat, h.valid.share_self γ fun _ => h.pos.le, Weight.const, Weight.IsMean.mass_eq] at this
  linarith [h.generates]

theorem share_preact (i : L ≤ M.lat) (j : J ≤ N.lat) :
    γ.lenShare (M.vanish fun _ => θ) (L ⊓ s.submodulePreimage (J.pow ι)) ≤ Nat.card ι * γ.lenShare (N.vanish fun _ => k + θ) J + ε * θ * M.rank := by
  have a : s.act (L ⊓ s.submodulePreimage (J.pow ι)) ≤ J.pow ι := act_le_iff.2 inf_le_right
  have b : J.pow ι ≤ N.lat.pow ι := by gcongr
  refine (h.share_le (inf_le_left.trans i)).trans (add_le_add ?_ le_rfl)
  rw [lenShare_pull γ (a.trans b), ← lenShare_pow γ j]; exact γ.lenShare_le_lenShare _ a

omit h in
theorem len_preact (i : s.act L ≤ Z.pow ι) (w : Z ≲ J) : L ≲ s.submodulePreimage (J.pow ι) ∧ len L (s.submodulePreimage (J.pow ι)) ≤ Nat.card ι * len Z J := by
  have v : Z.pow ι ≲ J.pow ι := by gcongr
  rw [← act_within_iff, ← len_act_eq s (by within), ← len_pow ..]; exact ⟨by within, len_mono_left i _⟩

theorem hull_le (i : L ≤ M.lat) (j : s.act L ≤ Z.pow ι) (z : Z ≤ N.lat) (l : 0 ≤ Λ) :
    γ.lenHull Λ L (M.vanish fun _ => θ) ≤ Nat.card ι * γ.lenHull Λ Z (N.vanish fun _ => k + θ) + Λ * (ε * θ * M.rank) := by
  have m := γ.isLenMinimiser Λ Z (N.vanish fun _ => k + θ)
  obtain ⟨w, a⟩ := len_preact j m.within
  rw [← m.eq]; linarith [γ.lenHull_le_inf Λ L (M.vanish fun _ => θ) _ w, mul_le_mul_of_nonneg_left (h.share_preact i (m.le.trans z)) l]

omit [γ.IsMean] in
theorem le_hull (z : Z ≤ N.lat) (r : R ≤ N.lat) (w : Z ≲ R) (l : 0 ≤ Λ) : Nat.card ι * γ.lenHull Λ Z (N.vanish fun _ => k + θ) ≤
    γ.lenHull Λ M.lat (M.vanish fun _ => θ) + len (Z.pow ι) (s.act M.lat ⊔ R.pow ι) +
      Λ * (Nat.card ι * γ.lenShare (N.vanish fun _ => k + θ) R + ε * θ * M.rank) := by
  have m := γ.isLenMinimiser Λ M.lat (M.vanish fun _ => θ)
  generalize γ.lenMinimiser Λ M.lat _ = J at m
  have a : s.act J ≤ N.lat.pow ι := (act_mono s m.le).trans h.le
  have b : R.pow ι ≤ N.lat.pow ι := by gcongr
  have c : Z.pow ι ≲ R.pow ι := by gcongr
  have d := m.within.act s
  refine (mul_lenHull_le_pow γ ι (by within_all) l).trans ?_
  have share := lenShare_pow (ι := ι) γ r (k + θ)
  have own := h.le_share m.le
  simp only [pow_vanish, lenShare_pull γ a] at own ⊢
  have u : N.lat.pow ι ≲ᵤ vanish (N.lat.pow ι) (fun z => (N.kernel z).pow ι) fun _ => k + θ := by within_all
  generalize vanish (N.lat.pow ι) (fun z => (N.kernel z).pow ι) (fun _ => k + θ) = B at *
  have sum := (γ.lenShare_le_lenShare B (inf_le_right (a := Z.pow ι))).trans (γ.lenShare_sup_le B (s.act J) (R.pow ι))
  rw [← m.eq, ← share]
  linarith [γ.lenHull_le_inf Λ (Z.pow ι) B (s.act J ⊔ R.pow ι), mul_le_mul_of_nonneg_left sum l, mul_le_mul_of_nonneg_left own l,
    len_triangle (Z.pow ι) (s.act M.lat ⊔ R.pow ι) (s.act J ⊔ R.pow ι), len_sup_right _ _ (R.pow ι) d, len_act_le s _ _ m.within]

end Maps

theorem exists_space {T : Set Site} (n : N.Valid) (c : T.Countable) (d : Disjoint T N.sites) (o : On Tᶜ s.graph) (i : s.act (ball 0) ≤ N.lat.pow ι) [Nonempty ι] :
    ∃ M : Space K P, M.Valid ∧ M.source = ⊤ ∧ M.rank = min (Nat.card ι * N.rank) 1 ∧ Disjoint T M.sites ∧ N.sites ⊆ M.sites ∧ On M.sites s.graph ∧
      ∀ z, s.image (M.kernel z) ≤ (N.kernel z).pow ι := by
  obtain ⟨S, sub, cS, o⟩ := On.exists_countable o
  obtain ⟨Q, q, -, U, cU, dU, oQ⟩ := (rich_top (Ω := K)).ample.exists_scale (c.union (n.countable.union cS))
  let A z := s.graph.relPreimage ((N.kernel z).pow ι)
  have a (z) : On (N.sites ∪ S) (A z) := Class.relPreimage _ (On.inr o) (by sites [n.kernel_on z])
  have : 0 < Nat.card ι := Nat.card_pos
  obtain ⟨ρ, e⟩ : ∃ ρ, min (Nat.card ι * N.rank) 1 = ρ := ⟨_, rfl⟩
  have one : 0 ≤ 1 - ρ := sub_nonneg.2 (e ▸ min_le_right ..)
  have big (z) : 1 - ρ ≤ rk (A z) := by
    have top : s.graph.relPreimage (N.source.pow ι) = ⊤ := by simpa [preact_eq_relPreimage] using span.mono (act_le_iff.1 i)
    have := ((Nearly.nearly_zero_excess (N.source.pow ι) ((N.kernel z).pow ι)).relPreimage (ValuedField.sub s.graph)).excess_span_le
    have := Fintype.ofFinite ι
    rw [sub_le_comm, ← e]; exact le_min (by simp_all [excess_of_ge₂, n.rank_eq, A]) (by simp)
  refine ⟨⟨N.sites ∪ S ∪ U, ⊤, fun z => A z ⊓ Q ((1 - ρ) / rk (A z)), ρ⟩, ⟨(n.countable.union cS).union cU, Class.top _,
    fun z => Class.inf _ (On.inl (a z)) (On.inr (oQ _)), fun z => ?_, e ▸ lt_min (by have := n.rank_pos; positivity) one_pos⟩, rfl, e.symm, by dsimp only; sites,
    by grind, On.inl (On.inr o), fun z => Lin.Map.image_le_iff.2 inf_le_left⟩
  have this (t : ℝ) : Indep (A z) (Q t) := On.indep (a z) (oQ t) (dU.mono_left Set.subset_union_right)
  rw [excess_of_ge₂ le_top, (this _).rk_inf, q.rk_eq (div_nonneg one (rk_nonneg _)) (div_le_one_of_le₀ (big z) (rk_nonneg _)),
    mul_div_cancel_of_imp' fun h => le_antisymm (h ▸ big z) one]; simp

end RankTwoForms.Heights.Complete
