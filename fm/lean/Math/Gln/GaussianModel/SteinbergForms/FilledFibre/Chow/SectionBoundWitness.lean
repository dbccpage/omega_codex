import Gln.GaussianModel.SteinbergForms.FilledFibre.Chow.BoundPropagation
import Gln.GaussianModel.SteinbergForms.FilledFibre.Chow.ShortSectionVanishing

noncomputable section
namespace SteinbergForms.Filling.Chow
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Set MeasureTheory MulOpposite Stokes Stokes.Make
open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Bop (Deep IsProj)
open SteinbergRankThree (Bop AdicField)
open SteinbergForms.Leaf (Pt Setting Rim Roots Shrinks)
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G : Type} [Group Γ] [Group G] [TopologicalSpace G]
  [MeasureSpace G] {L : Setting K (m + 1) Γ G} {b : Stage.Back L} {A : Leaf.Annulus} {c : Rim} {μ ε : ℝ}
  {Q : Problem K (m + 1) G} {𝒟 : Set (Pt (m + 1))} {α κ N D ω : ℝ} {U : Set (Roots ℂ_[ℓ])} {c' : Rim} {γ : NNRat}

theorem len_le_of_near {x y e : Bop K} {h s t u : ℝ} (dx : Deep (h - 1) x) (d : Deep t (e * y - x)) (de : Deep 0 e) (s0 : 0 ≤ s) (u0 : 0 ≤ u) (l : h + s + u ≤ t) :
    u * x.len (h + s) ≤ (s + 1) * y.len t := by
  have a := x.mul_count_le (show h + s ≤ t by linarith)
  grw [Bop.len_le_add t x (e * y), ← neg_sub (e * y), d.neg.len, add_zero, de.len_mul_left (t := t) y] at a
  grw [dx.len_le (t := h + s) (by linarith), ← a]; nlinarith [mul_nonneg (x.count_nonneg (h + s)) (sub_nonneg.2 l)]

theorem Well.steep (W : Well A c' γ D ω) (i : Nested c c' D) {θ w β l r a : ℝ} (t0 : 0 < θ) {z : Pt (m + 1)} (n : z.base ∉ A.set (γ + γ)) :
    W.val c w (β + θ / γ) l (r + θ) 0 (a + θ) z ≤ W.val c w β l r 0 a z := by
  have g0 := W.pos; have pos := div_pos t0 g0; have := mul_nonneg t0.le (W.nonneg z.base)
  simp only [val, level, add_assoc (low z _), W.depthSum_eq_piecewise i]
  simp only [Leaf.Annulus.set, mem_ofPred_eq, not_and_or, not_forall, not_le] at n
  obtain n | ⟨e, k, n⟩ := n
  · have u : dip W.auxiliary_fact₅ z.base ≤ c'.depth - γ := (loweredWeight_le (W.hole_centre ▸ W.centre ▸ n.le)).trans (by linarith [W.outer])
    split <;> linarith [mul_le_mul_of_nonneg_left u pos.le, div_mul_cancel₀ θ g0.ne']
  · have := mul_le_mul_of_nonneg_left (W.edge _ e k (n.le.trans (Leaf.negPower_anti (by linarith)))) t0.le
    split; exacts [by linarith [mul_le_mul_of_nonneg_left ‹dip _ _ ≤ _› pos.le], by linarith]

theorem Well.mass_zero (W : Well A c' γ D ω) (c e β l r) : W.mass c β l r 0 = W.mass e β l r 0 := by simp [mass]

theorem Well.exists_le (W : Well A c' γ D ω) : ∃ η > 0, ∀ y ∈ A.set 0, η ≤ ‖y - c'.centre‖₊ ∧ η ≤ ‖Roots.log y‖₊ :=
  let ⟨r, p, h⟩ := A.off
  ⟨min (Leaf.pw W.auxiliary_fact₅.depth) ⟨r, p.le⟩, lt_min (Leaf.negPower_pos _) p, fun y i => ⟨min_le_of_left_le (W.hole_centre ▸ W.hole_deep.1 y i), min_le_of_right_le (h y (by simpa using i.1) (by simpa using i.2))⟩⟩

theorem eventually_well {η : NNReal} (p : 0 < η) (c' : Rim) : ∀ᶠ D in atTop, ∀ {A γ ω}, Well A c' γ D ω → ∀ {y} {ν : ℝ}, η ≤ ‖y - c'.centre‖₊ ∧ η ≤ ‖Roots.log y‖₊ → ν ≤ γ →
    ‖y - c'.centre‖₊ ≤ Leaf.pw (A.depth + ν) → y ∈ A.set ν := by
  obtain ⟨r, q, small⟩ := Roots.exists_le_norm ℂ_[ℓ] p
  obtain ⟨d, -, l⟩ := Leaf.Potential.exists_btwn (lt_min (show (0 : NNReal) < ⟨r, q.le⟩ from q) p)
  replace l := le_min_iff.1 l.le
  refine (eventually_ge_atTop (d : ℝ)).mono fun D k A γ ω W y ν h n i => ⟨W.centre ▸ i, fun e j => le_trans (b := Leaf.pw d) (Leaf.negPower_anti (by linarith [(W.holes e j).1, W.pos])) ?_⟩
  obtain z | z := (W.holes e j).2
  exacts [z ▸ l.2.trans h.1, l.1.trans (small _ (h.2.trans ((y - e.1).nnnorm_log_le.trans' (by simp [z]))))]

theorem Well.exists_witness {𝒬} (W : Well A c' γ D ω) (h : Uniform L.toG L.toSL 𝒟 𝒬) (dom : ∀ z : Pt (m + 1), z.base ∈ A.set 0 → z ∈ 𝒟) (b : Stage.Back L) (i : Nested c c' D)
    (gen : U ∈ generic c') (Φ) {τ : ℝ} (s0 : 0 < τ) (k0 : 0 ≤ κ) (N0 : 0 < N) (j : ℕ) : ∃ Z ⊆ {z ∈ A.zone γ (coords m) 1 | z.base ∈ U}, Leaf.Bounded Z ∧ ∃ C F,
      ∀ {Q : Problem K (m + 1) G} {α}, Q.Member 𝒬 𝒟 Φ τ α κ →
      ∀ {θ M w β l r a : ℝ} (h : ℝ), 0 < θ → 0 ≤ M → 0 ≤ w → l ≤ β → 0 ≤ r → a ≤ 0 → HoldsForStageData b A Q fun {R _} t => ∀ᶠ q in atTop, ∀ {B S} {x e : Bop K}, e.On (Q.free ∪ R.all ∪ R.far)ᶜ →
        Solution t Q (level w (.single c' β) (-(β * c'.depth))) B → JetColengthLeCost t Q (level w (.single c' β) (-(β * c'.depth))) B Z C N θ (κ * ((N + 1) * θ) + M) → ‖x‖ ≤ 1 →
        Obeys A R.cut q (W.val c w β l r 0 a) S → L.left Q.new S = S → Obeys A R.cut q (W.val c w β 0 r 0 (a + θ)) (op x • B - S) →
        ∃ T, Solution t Q (W.val c w (β + θ / γ) l (r + θ) 0 (a - 1 - h)) T ∧
          JetColengthLeCost t Q (W.val c w (β + θ / γ) l (r + θ) 0 (a - 1 - h)) T (region A (coords m) j) j N θ (κ * ((N + 1) * θ) + M + F) ∧
          (∀ {c} (X : L.Listing _ {c}) k, mean t X k T θ = mean t X k S (h + θ)) ∧ ∀ {V} {f : _ → ℝ},
            (L.left e S).IsBoundedByPow univ V (fun z => Leaf.pw (h + f z)) → (L.left e T).IsBoundedByPow univ V fun z => Leaf.pw (f z) := by
  classical
  have g0 := W.pos
  obtain ⟨Z, sub, bZ, C, F, spread⟩ := h.exists_spread dom b g0 (holds_mono (W.holds ⟨rfl, le_rfl, W.le⟩) (by linarith)) (inter_mem gen (generic_mem c' c'.centre)) Φ s0 k0 N0 j
  refine ⟨Z, fun _ i => (sub i).imp_right And.left, bZ, C, F, fun {Q α} member θ M w β l r a h t0 M0 w0 lβ r0 a0 => ?_⟩
  have pos := div_pos t0 g0
  have eq (β l r) : W.mass c β l r 0 = W.mass c' β l r 0 := by simp [mass]
  refine ((spread member (β := W.mass c (β + θ / γ) l (r + θ) 0) (β₁ := W.mass c β l r 0) (u := a - 1 - h - (β + θ / γ) * c'.depth) (u₁ := a - h - β * c'.depth) t0 M0 w0
    (by simp [W.mass_apply (·.2.not_ge W.le)]; linarith) (fun e n k => W.misses n n (eq .. ▸ k)) (W.nef le_rfl (by simpa))
    fun z => ⟨W.val_le i z, fun n => ?_⟩).and (.of fun Y k _ _ => eventually_read (ψ := W.val c w β 0 r 0 (a + θ)) k level_mild one_pos)).mono fun {R Y} t dZ ⟨spread, read⟩ => ?_
  · exact (W.steep (a := a - h) i t0 (n <| set_anti A (by linarith) ·)).trans' (by simp only [val, level]; linarith)
  obtain ⟨k, lk⟩ := exists_nat_ge h
  filter_upwards [eventually_ge_atTop (t.quality + k)] with q lq B S x e oe sol costs dx o new near
  obtain ⟨E, lE, cE, oe⟩ := oe.exists_countable
  obtain ⟨g, f, fix, same, off⟩ := sol.exists_copy dZ S ((Q.countable.mono (sdiff_subset (t := Q.free))).union cE) (by sites)
  have := R.sites; have := R.subset
  have left {e : Bop K} (o : e.On (R.all \ R.cells ∪ (Q.sites \ Q.free ∪ E))) : L.left e ((L.copy g f).map S) = (L.copy g f).map (L.left e S) := by
    rw [(L.copy g f).left _ (by sites), (o.mono (by sites)).fixed fix]
  replace o := Obeys.scale (q := t.quality) (χ := W.val c w β l r 0 (a - h)) (e := R.cut) ⟨⟨(Setting.isSection_copy f).2 o.1.1, (Setting.le_copy f).2 o.le⟩,
    by rw [left (R.on_cut.mono subset_union_left), o.cut]⟩ (.power (-h)) (by grw [← lq]; push_cast; linarith) (fun _ => by simp only [val, level]; linarith) (by omega)
  have key : Solution t Q _ _ := ⟨o.1, off.smul (Bop.on_power ..), o.2, by rw [map_smul, left (Q.on_new.mono fun _ i => .inr (.inl i)), new]⟩
  refine ⟨_, ⟨key.1.mono fun z _ => W.val_le i z, key.2, key.3, key.4⟩, spread _ key fun y home mem Λ inst => le_trans (pair_le_pair (Q.ball_le inst) le_rfl ?_) (costs y home mem Λ inst),
    fun X _ => ?_, fun {V f'} le => ?_⟩
  · have deep := read ⟨(Setting.isSection_copy f).2 (near.mono (by omega)).1.1, (Setting.le_copy f).2 (near.mono (by omega)).le⟩ y
    have u : dip W.auxiliary_fact₅ y.2.1.base = c'.depth := by simp [dip, Rim.size, W.hole_centre, (sub mem).2.2.out, W.le.trans W.hole_deep.2.le]
    have v := mul_nonneg t0.le (W.nonneg y.2.1.base); have v' := mul_nonneg r0 (W.nonneg y.2.1.base)
    rw [map_smul, op_smul_eq_mul, ← sub_sub_cancel (op x • B) S, map_sub, map_sub, (L.copy g f).smul, same, map_smul, ← (Stokes.commute_power ..).eq, Bop.lattice_power_mul, twist_twist,
      sub_eq_add_neg (op _ • _)]
    grw [Bop.lattice_add_le, Bop.deep_iff.1 deep.neg, op_smul_eq_mul, Bop.lattice_mul_le _ (by simpa), Hom.map_sup, twist_ball]
    simp only [val, level, add_assoc (low _ _), W.depthSum_eq_piecewise i, depthSum_single, truncatedDepth_eq_min W.hole_centre.symm (W.le.trans W.hole_deep.2.le), u, le_refl, ↓reduceIte, min_self]
    gcongr twist ?_ _ ⊔ ball ?_ <;> linarith
  · simp only [mean, map_smul, op_smul_eq_mul, len_mul_power, sub_neg_eq_add, add_comm θ, read_copy _ f fun s i => fix s (.inl (t.fractionData.subset.2 i)), Bop.len_perm]
  · rw [map_smul, left (oe.mono fun _ i => .inr (.inr i))]
    exact (((Setting.le_copy f).2 le).smul _).weaken fun z _ => by grw [deep_iff_nnnorm_le_power.1 (Deep.power _), ← Leaf.pw_add, neg_add_cancel_left]

theorem exists_chain {p : ℕ → ℕ → ℕ → Prop} {n : ℕ} (h : ∀ k < n, ∀ q, ∀ᶠ q' in atTop, p k q q') (q : ℕ) : ∃ f : ℕ → ℕ, (∀ k, q ≤ f k) ∧ ∀ k < n, p k (f (k + 1)) (f k) := by
  induction n generalizing p with
  | zero => exact ⟨fun _ => q, by simp⟩
  | succ n ih =>
    obtain ⟨f, a, b⟩ := ih (p := fun k => p (k + 1)) fun k l => h _ (by omega)
    obtain ⟨r, c, d⟩ := ((eventually_ge_atTop q).and (h 0 (by omega) (f 0))).exists
    exact ⟨(·.casesOn r f), by rintro (_ | k); exacts [c, a k], by rintro (_ | k) l; exacts [d, b k (by omega)]⟩

end SteinbergForms.Filling.Chow
