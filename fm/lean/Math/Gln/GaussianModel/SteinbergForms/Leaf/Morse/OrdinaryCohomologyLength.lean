import Gln.GaussianModel.SteinbergForms.Leaf.Morse.RegularReduction
namespace SteinbergForms.Leaf.Morse
open SteinbergRankThree (ordLen FiniteMod)
open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Half (Cl)
open Filter RamanujanBound RamanujanBound.Variety
open scoped NNReal
noncomputable section
variable [SteinbergRankThree.Datum] {n : ℕ} {Y S V : Set (Pt n)} {W : Finset (Block Y)} {s : Stage} {u w : Pt n → ℝ≥0} {I J : Type} [Fintype I] [Fintype J]

variable (s V w) in
def small : Submodule s.1.int (Pt n → Cl) where
  carrier := {f | ∀ z ∈ V, ‖f z‖₊ ≤ w z}
  zero_mem' := by simp
  add_mem' a b z m := Rigid.add_le (a z m) (b z m)
  smul_mem' c f a z m := (nnnorm_mul c.1 (f z)).trans_le (mul_le_of_le_one_of_le c.2.2 (a z m))

variable (s V w) in
def near : Submodule s.1.int (Pt n → Cl) where
  carrier := {f | ∃ g, s.Analytic V g ∧ f - g ∈ small V s w}
  zero_mem' := ⟨0, .const (zero_mem _), by simp⟩
  add_mem' := fun ⟨_, a, h⟩ ⟨_, b, k⟩ => ⟨_, a.add b, by rw [add_sub_add_comm]; exact add_mem h k⟩
  smul_mem' c _ := fun ⟨g, a, h⟩ => ⟨c • g, (Stage.Analytic.const c.2.1).mul a, by rw [← smul_sub]; exact Submodule.smul_mem _ c h⟩

variable (s) in
def Liftable (d e : W → ℤ) (r : ℝ) : Prop := ∀ Λ M : Submodule s.1.int (Pt n → Cl), ∀ w, (∀ z ∈ Y, w z < wt d z) → (∀ π : Chart W, Λ ≤ near π.set s w) →
  (⨅ π : Chart W, near π.set s (wt e)) ⊔ small Y s (wt d) ≤ M → FiniteMod Λ M ∧ ordLen Λ M ≤ r

def relations (S : Set (Pt n)) (v : I → Pt n → ℝ≥0) : AddSubgroup (I → ℤ) where
  carrier := {κ | ∃ c, ∀ z ∈ S, ∑ i, κ i * Real.log (v i z) = c}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := fun ⟨a, h⟩ ⟨b, k⟩ => ⟨a + b, fun z m => by simp [add_mul, Finset.sum_add_distrib, h z m, k z m]⟩
  neg_mem' := fun ⟨a, h⟩ => ⟨-a, by simpa⟩

theorem log_wt {z} (h : z ∈ Y) (κ : I → ℤ) (D : I → W → ℤ) : Real.log (wt (∑ i, κ i • D i) z) = ∑ i, κ i * Real.log (wt (D i) z) := by
  let φ : (W → ℤ) →+ ℝ := .mk' (Real.log <| wt · z) fun _ _ => by rw [wt_add h]; exact Real.log_mul (NNReal.coe_pos.2 (wt_pos h)).ne' (NNReal.coe_pos.2 (wt_pos h)).ne'
  exact (map_sum φ ..).trans (Finset.sum_congr rfl fun _ _ => (map_zsmul φ ..).trans (zsmul_eq_mul ..))

variable [NeZero n]

theorem Model.liftable (M : Model W) [M.Good] (aff : Affinoid Y) {d U : W → ℤ} {m r : ℕ} (h : M.layer.Lifts (nrm U 1 ^ m) d (d + m • U) (2 ^ r)) :
    Liftable M.s (d + m • U) d r := fun Λ N w l a b => by
  obtain ⟨T, t, card, h⟩ := h
  choose i g hg e using fun f : Λ => h _ (M.mem_loc aff (f := f) fun π => (a π f.2).imp fun _ => .imp_right fun h z m => (h z m).trans_lt (l z m.1))
  have pow (j : ℕ) : nrm U 1 ^ j = nrm (j • U) 1 := by
    induction j with
    | zero => ext; simp [nrm_apply]
    | succ j ih => rw [pow_succ, ih, ← nrm_mul, mul_one, succ_nsmul]
  have key (p q) (k : i p = i q) : p.1 - q.1 ∈ N := by
    obtain ⟨F, hF⟩ : ∃ F, nrm d F = g p - g q :=
      ⟨Subtype.val.extend (fun z => (g p - g q) z * triv d z) 0, funext fun z => by rw [nrm_apply, Subtype.val_injective.extend_apply]; simp⟩
    refine b (Submodule.mem_sup.2 ⟨F, (Submodule.mem_iInf _).2 (M.exists_analytic ?_), _, fun z j => ?_, add_sub_cancel ..⟩)
    · rw [hF, map_sub]; exact sub_mem (hg p) (hg q)
    have : M.layer.cls (nrm (d + m • U) (p.1 - q.1 - F * 1)) = 0 := by simp only [map_sub, nrm_mul, e, k, hF, ← pow, mul_comm (g p - g q), mul_sub]; abel
    simpa only [nnnorm_nrm, div_le_one (wt_pos j), mul_one] using M.layer.cls_eq_zero.1 this ⟨z, j⟩
  let Q := Λ.toAddSubgroup ⧸ N.toAddSubgroup.addSubgroupOf Λ.toAddSubgroup
  have le : ENat.card Q ≤ (2 ^ r : ℕ) := (ENat.card_le_card_of_injective (f := fun q : Q => i q.out)
    fun p q k => Quotient.out_equiv_out.1 (Quotient.exact (QuotientAddGroup.eq_iff_sub_mem.2 (key _ _ k)))).trans (mod_cast card)
  have : Finite Q := ENat.card_lt_top.1 (le.trans_lt (ENat.natCast_lt_top _))
  rw [ENat.card_eq_coe_natCard, Nat.cast_le] at le
  refine ⟨(Nat.card_pos (α := Q)).ne', (Real.logb_le_iff_le_rpow M.s.1.one_lt_residues (Nat.cast_pos.2 (Nat.card_pos (α := Q)))).2 ?_⟩
  exact_mod_cast le.trans (Nat.pow_le_pow_left (Nat.one_lt_cast.1 M.s.1.one_lt_residues) r)

structure Bump (u : Pt n → ℝ≥0) (ρ : Fin 4 → Pt n → ℝ≥0) (f : Fin 4 → Finset (Pt n → ℂ_[ℓ])) : Prop where
  two : 2 ≤ n
  vertical : Vertical u
  one : 1 ≤ u
  weights (k) : Vertical (ρ k)
  near (k) : ∀ g ∈ f k, Nearly {z | 1 < u z} (ρ k) g
  gen (k z) : 1 < u z → ρ k z = (f k).sup (‖· z‖₊)
  le (z) : 1 < u z → ρ 3 z ≤ ρ 0 z
  thin (𝒰 : Ultrafilter (Pt n)) : (∀ᶠ z in 𝒰, 1 < u z ∧ ρ 3 z < ρ 0 z) → ∀ t : Fin (2 * n - 3) → Pt n → ℂ_[ℓ],
    (∀ i, ∃ k ≠ 3, ∃ g ∈ f k, ∃ h ∈ f k, (∀ᶠ z in 𝒰, ‖h z‖₊ = ρ k z) ∧ t i = g / h) → ¬Free (𝒰 : Filter _) t

def family (ρ : Fin 4 → Pt n → ℝ≥0) (τ : J → Pt n → ℝ≥0) := Sum.elim (fun k => if k = 3 then ρ 0 / ρ 3 else ρ k) τ

theorem nearly_const (aff : Affinoid Y) (l : S ⊆ Y) (c : Cl) : Nearly S w fun _ => toC c :=
  ⟨0, one_pos, {Y}, by simpa, fun _ m => Finset.mem_singleton.1 m ▸ ⟨aff, fun _ => c, (analytic Y).algebraMap_mem c, by simp⟩⟩

theorem eventually_unit (aff : Affinoid Y) (l : S ⊆ Y) {d : Block Y →₀ ℤ} (h : ∀ y ∈ S, ∀ z ∈ S, weight d y = weight d z) : ∀ᶠ W : Finset (Block Y) in atTop,
    ∀ M : Model W, ∃ g : Y → Res, (∀ z : Y, z.1 ∈ S → g z ≠ 0) ∧ ∀ 𝒰 : Ultrafilter Y, (M.reduction S).set ∈ 𝒰 → (M.reduction S).Reg 𝒰 (degree W d) g := by
  obtain ⟨c, e⟩ : ∃ c : Cl, ∀ z ∈ S, ‖toC c‖₊ = weight d z := by
    obtain rfl | ⟨y, m⟩ := S.eq_empty_or_nonempty; · simp
    exact ⟨triv (degree d.support d) ⟨y, l m⟩, by simpa only [nnnorm_up, nnnorm_triv, wt_degree le_rfl] using h y m⟩
  filter_upwards [eventually_reg (nearly_const aff l c) (fun _ _ => rfl) fun z m => (e z m).le, eventually_ge_atTop d.support] with W k s M
  simp only [← wt_degree s] at e
  exact ⟨_, fun z m => (reduce_ne_zero (g := fun _ => toC c) (e z m).le).2 (e z m), k M⟩

variable {ρ : Fin 4 → Pt n → ℝ≥0} {f : Fin 4 → Finset (Pt n → ℂ_[ℓ])} (B : Bump u ρ f)
include B

theorem Bump.nnnorm_le {k g z} (m : g ∈ f k) (h : 1 < u z) : ‖g z‖₊ ≤ ρ k z := (Finset.le_sup (f := fun g : Pt n → ℂ_[ℓ] => ‖g z‖₊) m).trans (B.gen k z h).ge

theorem Bump.mixed (aff : Affinoid Y) (sub : {z | 1 < u z} ⊆ Y) {D : Fin 4 → Block Y →₀ ℤ} (hD : ∀ k, ∀ z ∈ Y, weight (D k) z = ρ k z)
    {Z : Set (Block Y →₀ ℤ)} (fin : Z.Finite) (hZ : ∀ d ∈ Z, ∀ y, 1 < u y → ∀ z, 1 < u z → weight d y = weight d z) :
    ∀ᶠ W : Finset (Block Y) in atTop, ∀ (M : Model W) [(M.reduction {z | 1 < u z}).Proper] (E : Set M.X.G) (Q : M.X.Mod), E.Finite → M.X.Coherent Q →
      M.X.supp Q ⊆ (M.reduction {z | 1 < u z}).points →
      Mixed ((fun k => degree W (D k)) '' {3}ᶜ ∪ {degree W (D 0) - degree W (D 3)}) E (degree W '' Z) (2 * n - 3 + 2) (size 1 Q) := by
  have quot (z) (m : z ∈ Y) : weight (D 0 - D 3) z = ρ 0 z / ρ 3 z := by rw [weight_sub m, hD _ z m, hD _ z m]
  have pos (z) (m : z ∈ Y) : 0 < ρ 3 z := (wt_pos m).trans_eq ((wt_degree le_rfl z).trans (hD 3 z m))
  have one (z) (m : 1 < u z) : ‖toC (1 : Cl)‖₊ ≤ ρ 0 z / ρ 3 z := by simpa [one_le_div (pos z (sub m))] using B.le z m
  filter_upwards [eventually_all.2 fun k => eventually_ge_atTop (D k).support, eventually_ge_atTop (D 0 - D 3).support,
    eventually_all.2 fun k => (eventually_all_finset _).2 fun g m => eventually_reg (B.near k g m) (hD k) fun _ => B.nnnorm_le m,
    eventually_reg (nearly_const aff sub 1) quot one, fin.eventually_all.2 fun d m => eventually_unit aff sub (hZ d m)] with W s₁ s₂ reg exc unit M _ E Q finE coh supp
  have eq (k) (z : Y) : wt (degree W (D k)) z = ρ k z := (wt_degree (s₁ k) z).trans (hD k z z.2)
  have le {k g} {z : Y} (m : g ∈ f k) (h : 1 < u z) := (B.nnnorm_le m h).trans (eq k z).ge
  have sys (k) : (M.reduction {z | 1 < u z}).System (degree W (D k)) (reduce (degree W (D k)) '' f k) := by
    refine ⟨fun m => Set.forall_mem_image.2 fun g i => reg k g i M _ m, fun {𝒰 _} o => Set.exists_mem_image.2 ?_⟩
    refine (𝒰.eventually_exists_mem_iff (f k).finite_toSet).1 (o.mem.mono fun z m => ?_)
    obtain ⟨g, i, l⟩ := (Finset.le_sup_iff (wt_pos z.2)).1 ((eq k z).trans (B.gen k z m)).le
    exact ⟨g, i, (reduce_ne_zero (le i m)).2 ((le i m).antisymm l)⟩
  refine Reduction.mixed (p := ℓ) (F := (fun k => reduce (degree W (D k)) '' f k) '' {3}ᶜ) (Set.forall_mem_image.2 fun k _ => ⟨_, sys k⟩) (Set.toFinite _) finE
    (Set.forall_mem_image.2 fun k m => ⟨_, ⟨k, m, rfl⟩, sys k⟩) (by exact ⟨0, by simp, rfl⟩) (sys 3) (exc M) (fun 𝒰 m o t h ind => ?_)
    (fun _ => M.not_indep aff (by omega)) (Set.forall_mem_image.2 fun d m => unit d m M) coh supp
  simp only [Ratio, Set.exists_mem_image] at h
  choose k hk g hg h hh ne e using h
  have top (i) : ∀ᶠ z : Y in 𝒰, ‖h i z‖₊ = ρ (k i) z := by filter_upwards [m, ne i] with z m o using ((reduce_ne_zero (le (hh i) m)).1 o).trans (eq ..)
  refine B.thin (𝒰.map (↑)) (eventually_map.2 ?_) (g / h) (fun i => ⟨k i, hk i, _, hg i, _, hh i, top i, rfl⟩) (ind.free (t := fun i z => g i z / h i z) fun i => ?_)
  · filter_upwards [m, o] with z m o
    have q := (wt_degree s₂ z).trans (quot z z.2)
    exact ⟨m, (B.le z m).lt_of_ne fun e => (reduce_ne_zero (g := fun _ => toC (1 : Cl)) ((one z m).trans q.ge)).2 (by rw [q, ← e]; simp [(pos z z.2).ne']) o⟩
  filter_upwards [m, ne i] with z m o
  have k := (res_ne_zero (div_triv_le (le (hh i) m))).1 o
  rw [← div_div_div_cancel_right₀ ((map_ne_zero toC).2 (triv_ne (d := degree W (D (‹_ → Fin 4› i))) z)), res_div (div_triv_le (le (hg i) m)) k, nnnorm_div, k, div_one, e]
  exact ⟨div_triv_le (le (hg i) m), rfl⟩

theorem Bump.exists_model {τ : J → Pt n → ℝ≥0} (hτ : ∀ j, Vertical (τ j)) (bdd : Bounded S) (sub : {z | 1 < u z} ⊆ S) :
    ∃ Y, Affinoid Y ∧ S ⊆ Y ∧ ∃ (W : Finset (Block Y)) (U : W → ℤ) (D : _ → W → ℤ), (∀ z ∈ Y, wt U z = u z) ∧ (∀ z ∈ Y, ∀ i, wt (D i) z = family ρ τ i z) ∧
      ∀ᶠ s in atTop, ∃ C : ℕ, ∀ (N m : ℕ) (a : _ → ℕ) (b : _ → ℤ), 1 ≤ m → m ≤ N → (∀ i, a i ≤ N) → (∀ j, a (.inr j) = 0) →
        ∀ κ ∈ relations {z | 1 < u z} (family ρ τ), (∀ i, |b i - a i - κ i| ≤ m) →
          Liftable s (∑ i, b i • D i) (∑ i, b i • D i - m • U) (C * m ^ 2 * N ^ (2 * n - 2) : ℕ) := by
  obtain ⟨Y, aff, l, spans⟩ := bdd.exists_spans
  have deg {w} (h : Vertical w) : ∃ d : Block Y →₀ ℤ, ∀ z ∈ Y, weight d z = w z := let ⟨_, _, h, _⟩ := exists_blocks h aff; ⟨_, h⟩
  choose R hR using fun k => deg (B.weights k)
  choose T hT using fun j => deg (hτ j)
  obtain ⟨p, q, hU, gens⟩ := exists_blocks B.vertical aff
  have quot (z m) := weight_sub (z := z) m (.single p 1) (.single q 1)
  generalize Finsupp.single p (1 : ℤ) - .single q 1 = U at hU quot
  let D := Sum.elim (fun k => if k = 3 then R 0 - R 3 else R k) T
  have hD (z) (m : z ∈ Y) : ∀ i, weight (D i) z = family ρ τ i z := by
    rintro (k | j)
    exacts [by by_cases h : k = 3 <;> simp [D, family, h, weight_sub m, hR _ z m], hT j z m]
  obtain ⟨Z, hZ⟩ := (AddSubgroup.fg_iff_addSubmonoid_fg _).1
    ((Submodule.fg_iff_addSubgroup_fg _).1 (IsNoetherian.noetherian (relations {z | 1 < u z} (family ρ τ)).toIntSubmodule))
  let Φ := Fintype.linearCombination ℤ D
  have sum (W κ) : degree W (Φ κ) = ∑ i, κ i • degree W (D i) := by simp only [Φ, Fintype.linearCombination_apply, map_sum, map_zsmul]
  have all := eventually_all.2 fun i => eventually_ge_atTop (D i).support
  obtain ⟨W, mixed, sD, sU, pq⟩ := ((B.mixed aff (sub.trans l) hR (Z.finite_toSet.image Φ) (Set.forall_mem_image.2 fun κ m => by
    obtain ⟨c, h⟩ := hZ.le (AddSubmonoid.subset_closure m)
    obtain ⟨W, a, b⟩ := (all.and (eventually_ge_atTop (Φ κ).support)).exists
    have (z) (m : 1 < u z) : weight (Φ κ) z = c.exp := by
      have i := l (sub m)
      rw [← wt_degree b, ← Real.exp_log (NNReal.coe_pos.2 (wt_pos i)), sum, log_wt i, ← h z m]; simp only [wt_degree (a _), hD z i]
    exact fun y a z b => NNReal.eq ((this y a).trans (this z b).symm))).and (all.and ((eventually_ge_atTop U.support).and (eventually_ge_atTop {p, q})))).exists
  simp only [← wt_degree sU, ← wt_degree (sD _)] at hU quot hD
  refine ⟨Y, aff, l, W, _, _, hU, hD, ?_⟩
  filter_upwards [spans, Chart.eventually_has W, aff.eventually] with s ⟨ι, _, t, spans, small⟩ has stage
  let M : Model W := ⟨s, has, ι, t, spans⟩
  have := M.good stage
  have pts := M.points_eq aff (S := {z | 1 < u z}) (u := degree W U) (b := ⟨p, pq (by simp)⟩) (c := ⟨q, pq (by simp)⟩) (gens B.one) (by simpa [weight] using quot)
    fun z m => by simp [hU z m]
  have := M.proper pts fun j z m => small j z (sub m)
  obtain ⟨Q, coh, supp, lifts⟩ := (M.divisor aff fun z m => (B.one z).trans (hU z m).ge).exists_sheaf
  let E := insert (-degree W U) (.range (fun i => degree W (D i)) ∪ Set.range fun i => -degree W (D i))
  obtain ⟨C, h⟩ := mixed M E Q (Set.toFinite _) coh (pts ▸ supp)
  let c := Fintype.card (Fin 4 ⊕ J)
  refine ⟨C * (c + 2) * (2 * c + 2) ^ (2 * n - 2), fun N m a b one le ha zero κ hκ hb => ?_⟩
  have := lifts (∑ i, b i • degree W (D i) - m • degree W U) m (2 ^ (C * ((c + 2) * m * ((2 * c + 2) * N) ^ (2 * n - 2)))) fun j lt => by
    refine le_trans (le_of_eq (congrArg _ ?_)) ((h (c * N) (∑ i, a i • degree W (D i)) (c * m + m) (∑ i, (b i - a i - κ i) • degree W (D i) + (m - j) • -degree W U)
      (.sum _ ?_) (.add (.sum _ fun i => ?_) ((Ball.nsmul (.inl rfl) _).mono le_rfl (m.sub_le j))) (degree W (Φ κ)) ?_).trans (pow_le_pow_right₀ one_le_two ?_))
    · simp only [sum, sub_smul, Finset.sum_sub_distrib, natCast_zsmul, sub_nsmul _ lt.le, smul_neg]; abel
    · rintro (k | j)
      · refine (Ball.nsmul ?_ _).mono le_rfl (ha _)
        by_cases h : k = 3
        exacts [.inr (by simp [D, h]), .inl ⟨k, h, by simp [D, h]⟩]
      · rw [zero, zero_smul]; exact .zero _
    · exact (Ball.zsmul (A := E) (.inr (.inl ⟨i, rfl⟩)) (.inr (.inr ⟨i, rfl⟩)) _).mono le_rfl (by have := hb i; grind)
    · rw [← AddMonoidHom.map_mclosure, ← AddMonoidHom.map_mclosure, hZ]; exact ⟨_, ⟨κ, hκ, rfl⟩, rfl⟩
    · rw [rate, show 2 * n - 3 + 1 = 2 * n - 2 by have := B.two; omega]; gcongr <;> linarith [Nat.mul_le_mul_left c le]
  rw [← pow_mul] at this
  convert M.liftable aff this using 2
  exacts [(sub_add_cancel ..).symm, by rw [mul_pow]; ring]

end
end SteinbergForms.Leaf.Morse
