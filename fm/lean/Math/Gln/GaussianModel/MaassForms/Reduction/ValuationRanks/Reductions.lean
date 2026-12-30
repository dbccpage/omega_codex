import Gln.GaussianModel.MaassForms.Reduction.ValuationRanks.Category
import Gln.GaussianModel.MaassForms.Reduction.ValuationRanks.Scales
import Gln.GaussianModel.MaassForms.RichFields.UltralimitMaps
import Gln.GaussianModel.MaassForms.RemoteFields.Depth.Basic

namespace Maass.Reduction.ValuationRanks.Valuations
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Lin.Sub Filter Topology
open GaussianFoundations.Places (val)
noncomputable section

theorem IsEnd.tendsto {l} (h : IsEnd l) {f : ℝ → ℝ} (m : Monotone f) {a b} (k : ∀ s, f s ∈ Set.Icc a b) : Tendsto f l (𝓝 (limUnder l f)) := by
  obtain rfl | rfl := h
  exacts [tendsto_nhds_limUnder ⟨_, m.tendsto_nhdsGT 0⟩, tendsto_nhds_limUnder ⟨_, tendsto_atTop_ciSup m ⟨b, Set.forall_mem_range.2 fun s => (k s).2⟩⟩]

variable {L : Lin} [World L] [Sheaves L] [Places L] {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {l : Filter ℝ} {𝒰 : Ultrafilter ℕ}

theorem Powers.Smith.r_inv_le {v : L.Place} {ϖ : Powers v} {s} {a : L.Map ι κ} {c} (h : ϖ.Smith s a c) (t) : ϖ.r (-t) c ≤ ϖ.r s a - ϖ.r (min t s) a := by
  have p : (ϖ t • c).comp ((ϖ t)⁻¹ • a.comp (c.comp a)) = c.comp a := by ext1; simp [h.inv]
  have q : ((ϖ t)⁻¹ • a.comp (c.comp a)).comp (ϖ t • c) = a.comp c := by ext1; simp [h.inv]
  have := pol_add_inv (p ▸ h.source) (q ▸ h.target) (fun u => (congrArg _ congr($p u)).trans (by simp [smul_def, h.inv]))
    fun u => (congrArg _ congr($q u)).trans (by simp [smul_def, h.inv])
  rw [p, h.rk_source, ← Powers.r, h.r_low, ← ϖ.r_at_zero, ϖ.r_smul, zero_sub] at this; linarith

variable (L) in
structure Depths where
  v : ℕ → L.Place
  ϖ (n : ℕ) : Powers (v n)
  Δ : ℕ → ℝ
  pos (n : ℕ) : 0 < Δ n

variable [HasCopies L]

omit [Sheaves L] [Places L] in
theorem exists_terms (a : (FieldUltrapower 𝒰 L).Map ι κ) : ∃ b : ℕ → L.Map ι κ, ultralimitMap 𝒰 b = a := by
  obtain ⟨X, _, e⟩ := exists_ultralimit_eq a.graph
  obtain ⟨b, _, -, h⟩ := exists_ultralimitMap (φ := a) (fun _ => rich_top) (e ▸ SubField.uprod_ultralimit (by simp))
  exact ⟨b, h⟩

omit [Sheaves L] [Places L] [HasCopies L] in
theorem ultralimitMap_sub (a b : ℕ → L.Map ι κ) : ultralimitMap 𝒰 (fun n => a n - b n) = ultralimitMap 𝒰 a - ultralimitMap 𝒰 b := by
  have e {K : Lin} (a b : K.Map ι κ) : a - b = (Lin.Map.ofMat (.fst - .snd)).comp ((a.prod b).comp (.ofMat (.pair 1 1))) := by ext; simp
  have : ultralimitMap 𝒰 (fun n => (a n).prod (b n)) = (ultralimitMap 𝒰 a).prod (ultralimitMap 𝒰 b) := Lin.Map.graph_injective (by rw [← ultralimit_graph]; simp [Lin.Map.graph_prod])
  simp [e, this]

namespace Depths
variable (D : Depths L) (η θ : ℝ) (a a' : (FieldUltrapower 𝒰 L).Map ι κ) (b : (FieldUltrapower 𝒰 L).Map κ μ)

def ρ : ℝ := limUnder 𝒰 fun n => (D.ϖ n).r (η * D.Δ n) ((exists_terms a).choose n)

variable (𝒰) in
theorem tendsto_r (a : ℕ → L.Map ι κ) : Tendsto (fun n => (D.ϖ n).r (η * D.Δ n) (a n)) 𝒰 (𝓝 (D.ρ η (ultralimitMap 𝒰 a))) := by
  have e := (exists_terms (ultralimitMap 𝒰 a)).choose_spec
  refine (Remote.tendsto_limUnder_of_mem fun n => ⟨Powers.r_nonneg .., Powers.r_le_card ..⟩).congr_dist ?_
  generalize (exists_terms (ultralimitMap 𝒰 a)).choose = b at e
  have (a b : ℕ → L.Map ι κ) (e : ultralimitMap 𝒰 a = ultralimitMap 𝒰 b) : Tendsto (fun n => rk (a n - b n).range) 𝒰 (𝓝 0) := by
    simpa [ultralimitMap_sub, e] using tendsto_rk_ultralimit 𝒰 fun n => (a n - b n).range
  refine squeeze_zero (by simp) (fun n => abs_sub_le_iff.2 ?_) (add_zero (0 : ℝ) ▸ (this a b e.symm).add (this b a e))
  constructor <;> linarith [(D.ϖ n).r_le_add_rk (η * D.Δ n) (a n) (b n), (D.ϖ n).r_le_add_rk (η * D.Δ n) (b n) (a n), rk_nonneg (a n - b n).range, rk_nonneg (b n - a n).range]

theorem ρ_mem : D.ρ η a ∈ Set.Icc 0 (rk a.range) := by
  obtain ⟨a, rfl⟩ := exists_terms a
  exact ⟨ge_of_tendsto' (D.tendsto_r ..) (by simp), le_of_tendsto_of_tendsto' (D.tendsto_r ..) (by simpa using tendsto_rk_ultralimit 𝒰 fun n => (a n).range) fun _ => Powers.r_le_rk ..⟩

theorem monotone_ρ : Monotone (D.ρ · a) := fun _ _ l => by
  obtain ⟨a, rfl⟩ := exists_terms a
  exact le_of_tendsto_of_tendsto' (D.tendsto_r ..) (D.tendsto_r ..) fun n => by have := D.pos n; gcongr

theorem ρ_add : D.ρ η (a + a') ≤ D.ρ η a + D.ρ η a' := by
  obtain ⟨a, rfl⟩ := exists_terms a; obtain ⟨b, rfl⟩ := exists_terms a'
  rw [show ultralimitMap 𝒰 a + ultralimitMap 𝒰 b = ultralimitMap 𝒰 fun n => a n + b n by rw [← eq_sub_iff_add_eq, ← ultralimitMap_sub]; simp]
  exact le_of_tendsto_of_tendsto' (D.tendsto_r ..) ((D.tendsto_r ..).add (D.tendsto_r ..)) fun _ => Powers.r_add ..

theorem ρ_comp : D.ρ (η + θ) (b.comp a) ≤ D.ρ η b + D.ρ θ a := by
  obtain ⟨a, rfl⟩ := exists_terms a; obtain ⟨b, rfl⟩ := exists_terms b
  rw [← ultralimitMap_comp]
  exact le_of_tendsto_of_tendsto' (D.tendsto_r ..) ((D.tendsto_r ..).add (D.tendsto_r ..)) fun _ => add_mul η θ _ ▸ Powers.r_comp ..

@[simp] theorem ρ_perm (g) : D.ρ η ((perm g).onMap a) = D.ρ η a := by
  obtain ⟨a, rfl⟩ := exists_terms a
  rw [show (perm g).onMap (ultralimitMap 𝒰 a) = ultralimitMap 𝒰 fun n => (perm g).onMap (a n) from Lin.Map.graph_injective (by
    simp only [← ultralimit_graph, ← Hom.map_graph, ultralimit_perm])]
  exact tendsto_nhds_unique (D.tendsto_r ..) (by simpa using D.tendsto_r 𝒰 η a)

theorem ρ_one {η} (p : 0 < η) : D.ρ η (1 : (FieldUltrapower 𝒰 L).Map ι ι) = Nat.card ι := by
  simpa [Powers.r_one _ (mul_pos p (D.pos _)), eq_comm] using D.tendsto_r 𝒰 η fun _ => (1 : L.Map ι ι)

variable (e : IsEnd l)
include e

theorem tendsto_ρ : Tendsto (D.ρ · a) l (𝓝 (limUnder l (D.ρ · a))) := e.tendsto (D.monotone_ρ a) (D.ρ_mem · a)

theorem tendsto_of_pol {a : ℕ → L.Map ι κ} (h : ∀ n, pol (val (D.v n)) (a n) ≤ 0) : Tendsto (fun η => D.ρ (-η) (ultralimitMap 𝒰 a)) l (𝓝 0) :=
  tendsto_nhds_of_eventually_eq <| e.pos.mono fun η p => tendsto_nhds_unique (D.tendsto_r ..) <| tendsto_nhds_of_eventually_eq <|
    .of_forall fun n => Powers.r_of_nonpos _ (h n) (by nlinarith [D.pos n])

variable (𝒰) in
def category : Category (FieldUltrapower 𝒰 L) := have := e.neBot
  { Has a := Tendsto (fun η => D.ρ (-η) a) l (𝓝 0)
    rank a := limUnder l (D.ρ · a)
    ofMat m := by simpa using D.tendsto_of_pol (𝒰 := 𝒰) e fun _ => (pol_ofMat m).le
    add h h' := squeeze_zero (fun _ => (D.ρ_mem ..).1) (fun _ => D.ρ_add ..) (by simpa using h.add h')
    comp h h' := squeeze_zero (fun _ => (D.ρ_mem ..).1) (fun η => le_of_eq_of_le (by congr 1; ring) (D.ρ_comp ..))
      ((add_zero (0 : ℝ) ▸ h.add h').comp (e.mul one_half_pos))
    copy := by simp
    nonneg a := ge_of_tendsto' (D.tendsto_ρ a e) fun _ => (D.ρ_mem ..).1
    rank_add a b := le_of_tendsto_of_tendsto' (D.tendsto_ρ _ e) ((D.tendsto_ρ a e).add (D.tendsto_ρ b e)) fun _ => D.ρ_add ..
    rank_left h := (le_of_tendsto_of_tendsto' (D.tendsto_ρ _ e) (h.add ((D.tendsto_ρ _ e).comp (e.mul two_pos)))
      fun _ => le_of_eq_of_le (by congr 1; ring) (D.ρ_comp ..)).trans_eq (zero_add _)
    rank_right h := (le_of_tendsto_of_tendsto' (D.tendsto_ρ _ e) (((D.tendsto_ρ _ e).comp (e.mul two_pos)).add h)
      fun _ => le_of_eq_of_le (by congr 1; ring) (D.ρ_comp ..)).trans_eq (add_zero _)
    rank_copy := by simp
    rank_proj {ι _ p} _ i := tendsto_nhds_unique (D.tendsto_ρ p e) <| tendsto_nhds_of_eventually_eq <| e.pos.mono fun η z => by
      have := D.ρ_add η p (1 - p); rw [add_sub_cancel, D.ρ_one z] at this
      linarith [(D.ρ_mem η p).2, (D.ρ_mem η (1 - p)).2, p.rk_ker_add_range, rk_mono (show (1 - p).range ≤ p.ker by simp [SetLike.le_def, i])] }

theorem splits (u : ↑𝒰 ≤ (atTop : Filter ℕ)) {E : ℕ → SubField L} (const : ∀ n, constants L ≤ E n) : (D.category 𝒰 e).Splits (SubField.uprod 𝒰 E).toClass where
  proj := by
    rintro ι _ _ ⟨A, _, m, rfl⟩
    choose p m k using fun n => exists_proj (D.v n) (.of_le (const n)) (m n)
    refine ⟨ultralimitMap 𝒰 p, ⟨_, inferInstance, m, ultralimit_graph _⟩, D.tendsto_of_pol e (k · |>.pol), ?_, ?_⟩
    · simpa [SetLike.le_def] using ultralimit_mono₄ (𝒰 := 𝒰) (X := fun n => (p n).range) (Y := A) (.of_forall (k · |>.range.le))
    · simpa [SetLike.le_def, ultralimitMap_sub, sub_eq_zero] using ultralimit_mono₄ (𝒰 := 𝒰) (X := A) (Y := fun n => (p n - 1).ker) (.of_forall fun n _ m => by simp [(k n).fix m])
  split {ι κ _ _ a} h _ := by
    have := e.neBot
    obtain ⟨a, _, m, rfl⟩ := exists_ultralimitMap (fun n => Integers.rich (const n)) h
    obtain ⟨R, t⟩ : ∃ R, Tendsto (D.ρ · (ultralimitMap 𝒰 a)) l (𝓝 R) := ⟨_, D.tendsto_ρ _ e⟩
    obtain ⟨s, slow⟩ : ∃ s : ℕ → ℝ, Tendsto (fun n => (D.ϖ n).r (s n) (a n)) 𝒰 (𝓝 R) := by
      choose s h using fun n : ℕ => exists_lt_of_ciInf_lt (lt_add_of_pos_right (⨅ s, dist ((D.ϖ n).r s (a n)) R) (Nat.one_div_pos_of_nat (n := n)))
      refine ⟨s, Metric.tendsto_nhds.2 fun ε p => ?_⟩
      obtain ⟨η, k⟩ := (Metric.tendsto_nhds.1 t ε p).exists
      filter_upwards [(((D.tendsto_r 𝒰 η a).dist (tendsto_const_nhds (x := R))).add
        (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left u)).eventually_lt_const (u := ε) (by simpa)] with n k
      grw [h n, ciInf_le ⟨0, Set.forall_mem_range.2 (by simp)⟩ (η * D.Δ n)]; exact k.le
    choose c mc k using fun n => (D.ϖ n).exists_smith (.of_le (const n)) (m n) (s n)
    have low (η) : Tendsto (fun n => (D.ϖ n).r (min (η * D.Δ n) (s n)) (a n)) 𝒰 (𝓝 (min (D.ρ η (ultralimitMap 𝒰 a)) R)) :=
      ((D.tendsto_r 𝒰 η a).min slow).congr fun n => ((D.ϖ n).monotone_r _).map_min.symm
    have lim := t.min (tendsto_const_nhds (x := R))
    refine ⟨ultralimitMap 𝒰 c, ⟨_, inferInstance, mc, ultralimit_graph _⟩, squeeze_zero (fun _ => (D.ρ_mem ..).1) (fun η => le_of_tendsto_of_tendsto' (D.tendsto_r ..)
      (slow.sub (low η)) fun n => neg_mul η _ ▸ (k n).r_inv_le _) (by simpa using lim.const_sub R), fun w => ?_, ?_⟩
    · simpa using congrArg (ultralimitMap 𝒰 · w) (show (fun n => (c n).comp ((a n).comp (c n))) = c from funext fun n => Lin.Map.ext (k n).inv)
    · refine le_of_tendsto_of_tendsto' (D.tendsto_ρ _ e) (by simpa using t.sub lim) fun η => ?_
      rw [← ultralimitMap_comp, ← ultralimitMap_comp, ← ultralimitMap_sub]
      exact le_of_tendsto_of_tendsto' (D.tendsto_r ..) ((D.tendsto_r ..).sub (low η)) fun n => by simp [← (k n).r_high, Lin.Map.comp_sub]

omit e

variable {k : Lin} [Tensor k] (l) in
structure IsReduction (x : Galois.Point (FieldUltrapower 𝒰 L) k) : Prop where
  isEnd : IsEnd l
  onto : Onto x
  acts {ι κ : Type} [Finite ι] [Finite κ] {a : (FieldUltrapower 𝒰 L).Map ι κ} : Tendsto (fun η => D.ρ (-η) a) l (𝓝 0) →
    ∃ a', HasValue x.toSpec a a' ∧ Tendsto (D.ρ · a) l (𝓝 (rk a'.range))
  values {E : ℕ → SubField L} : (∀ n, constants L ≤ E n) → ∃ Q : Class k, ∀ {ι : Type} [Finite ι] (X : k.Sub ι), Q X ↔ ∃ A, SubField.uprod 𝒰 E A ∧ x A = X

theorem exists_isReduction (e : IsEnd l) (u : ↑𝒰 ≤ (atTop : Filter ℕ)) : ∃ (k : Lin) (_ : Tensor k) (x : Galois.Point (FieldUltrapower 𝒰 L) k), D.IsReduction l x := by
  have s := D.splits e u fun _ => le_top
  rw [show SubField.uprod 𝒰 (fun _ => (⊤ : SubField L)) = ⊤ from top_unique fun _ _ X _ =>
    let ⟨_, _, e⟩ := exists_ultralimit_eq X; e ▸ SubField.uprod_ultralimit (by simp)] at s
  obtain ⟨V⟩ := (D.category 𝒰 e).nonempty_vectors
  exact ⟨V.lin s, inferInstance, V.point s, e, fun _ _ => V.onto s, fun h => let ⟨a, x, y⟩ := V.exists_hasValue s h; ⟨a, x, by rw [y]; exact D.tendsto_ρ _ e⟩,
    fun h => ⟨V.values s (D.splits e u h), fun _ => .rfl⟩⟩

variable {D} {k : Lin} [Tensor k] {x : Galois.Point (FieldUltrapower 𝒰 L) k}

theorem IsReduction.tendsto_image (h : D.IsReduction l x) {f : ℕ → L.Map ι κ} (i : ∀ n, pol (val (D.v n)) (f n) ≤ 0) (A : ℕ → L.Sub ι) :
    ∃ f', HasValue x.toSpec (ultralimitMap 𝒰 f) f' ∧ Tendsto (fun η => limUnder 𝒰 fun n => (D.ϖ n).rOn (η * D.Δ n) (A n) (f n)) l (𝓝 (rk (f'.image (x (ulim 𝒰 A))))) := by
  choose e k using fun n => (⟨_, isProj (D.v n) (A n)⟩ : ∃ e, IsProj (D.v n) (A n) e)
  obtain ⟨p, a, -⟩ := h.acts (D.tendsto_of_pol h.isEnd (k · |>.pol)); obtain ⟨f', b, -⟩ := h.acts (D.tendsto_of_pol h.isEnd i)
  obtain ⟨g, c, t⟩ := h.acts (D.tendsto_of_pol h.isEnd fun n => (pol_comp ..).trans (add_nonpos (i n) (k n).pol))
  obtain rfl : _ = g := (b.comp a).unique (by simpa using c)
  have im : (ultralimitMap 𝒰 e).range = ulim 𝒰 A := by simpa using ultralimit_congr₄ (𝒰 := 𝒰) (.of_forall (k · |>.range))
  have idem : (ultralimitMap 𝒰 e).comp (ultralimitMap 𝒰 e) = ultralimitMap 𝒰 e := by rw [← ultralimitMap_comp]; congr 1; ext n u : 2; exact (k n).fix ((k n).mem _)
  have : x (ulim 𝒰 A) = p.range := x.eq_of_ge (by simpa [im] using x.image_le a ⊤) (im ▸ (a.rk_eq (DFunLike.congr_fun idem)).ge)
  exact ⟨f', b, by simpa [this, Powers.rOn_eq _ _ _ (k _), (D.tendsto_r 𝒰 _ fun n => (f n).comp (e n)).limUnder_eq] using t⟩

theorem IsReduction.tendsto_rk (h : D.IsReduction l x) (f : Mat ι κ) (A : ℕ → L.Sub ι) :
    Tendsto (fun η => limUnder 𝒰 fun n => (D.ϖ n).rOn (η * D.Δ n) (A n) (.ofMat f)) l (𝓝 (rk ((x (ulim 𝒰 A)).map f))) := by
  obtain ⟨g, e, t⟩ := h.tendsto_image (fun _ => (pol_ofMat f).le) A
  rw [ultralimitMap_ofMat] at e; simpa [e.unique (.ofMat f)] using t

end Depths

abbrev Powers.depths {v : L.Place} (ϖ : Powers v) : Depths L := ⟨fun _ => v, fun _ => ϖ, fun _ => 1, fun _ => one_pos⟩

theorem Depths.IsReduction.tendsto_ultrapowerDiagonal {k : Lin} [Tensor k] {x : Galois.Point (FieldUltrapower 𝒰 L) k} {v} {ϖ : Powers (L := L) v} (h : ϖ.depths.IsReduction l x) (f : Mat ι κ) (A) :
    Tendsto (ϖ.rOn · A (.ofMat f)) l (𝓝 (rk ((x (udiag 𝒰 L A)).map f))) := by
  simpa [tendsto_const_nhds.limUnder_eq] using h.tendsto_rk f fun _ => A

end
end Maass.Reduction.ValuationRanks.Valuations
