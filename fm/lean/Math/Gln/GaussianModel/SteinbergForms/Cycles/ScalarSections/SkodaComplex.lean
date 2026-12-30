import Gln.GaussianModel.SteinbergForms.Cycles.ScalarSections.SectionsInSubspaces

noncomputable section

namespace SteinbergForms.Scalar.Marks

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset Function SteinbergForms.Cube SteinbergForms.Frame

variable {Ω Ω' : Lin} [Tensor Ω] [Complete Ω] [Tensor Ω'] [Complete Ω'] {G : DimGroup} {P P' V E I : Type} [MulAction G P] [MulAction G P'] [Fintype V]
  [Fintype E] [Fintype I] [LinearOrder I] (D : Marks V E I) (F : Twigs G V E I) (T : V → Frame Ω G P) (γ α : Cell G)

set_option linter.unusedSectionVars false

def Steps (a : Option ℕ) : Prop := ∀ x ≤ D.range F T α, Monotone fun s => joint T ⊓ sᶜ.inf x ⊓ (D.power T γ a s ⊔ F.rel T s)

def test (a : ℕ) (b : Option ℕ) (k : ℕ) : Ω.Sub (Fin 2 × Finset I) :=
  .pi (fun j => cycles (fun s => joint T ⊓ (D.power T γ a s ⊔ F.rel T s)) (fun s => D.power T γ b s ⊔ F.rel T s) j k) ⊓ cond (D.range F T α) (·.2ᶜ)

def offset (κ : I → ℝ) (k : ℕ) (b : Fin 2 × Finset I → ℝ) : ℝ := ∑ p : Fin 2 × Finset I with #p.2 + p.1 = k, b p * ∏ i ∈ p.2ᶜ, κ i

variable {D F T γ α} {S : Variety Ω G P} {W : Set G} {τ : Width} {j a : ℕ} {b : Option ℕ}

theorem power_mem (C : Class Ω) {s} (h : ∀ a ∈ b, C ((T D.M).D (T D.N) (((a + ∑ i ∈ s, D.order i : ℕ) : ℝ) • γ))) : C (D.power T γ b s) := by
  cases b; exacts [C.bot, h _ rfl]

@[simp] theorem range_withCells (c : E → Cell G) : D.range (F.withCells c) T = D.range F T := rfl

theorem power_le (l : a ≤ b.getD a) : D.power T γ b ≤ D.power T γ a := fun s => by
  cases b; exacts [bot_le, D_anti _ _ (Cell.smul_le_smul (by simpa using l) _)]

theorem _root_.SteinbergForms.Scalar.Shape.peak_smul (X : Shape G) (p : τ.Pos) {ψ} (l : ψ ≤ X.hi) (k : a ≤ j) : (τ • (a : ℝ) • ψ).peak ≤ j • τ := fun i => by
  have := p i
  simp only [Cell.peak_scale p, Cell.peak_smul, max_eq_left a.cast_nonneg', Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
  grw [Cell.peak_mono l i, X.peak_le i, Pi.one_apply, k]; simp [mul_comm]

theorem _root_.SteinbergForms.Scalar.Shape.γ_le (X : Shape G) (m) : X.γ m ≤ X.hi := (X.inside m).le.trans (X.le_hi m)

namespace Fits

variable (f : D.Fits S.toFrames F T W τ j)
include f

theorem colour {v} (h : v = D.M ∨ v = D.N) : F.colour v = none := Option.eq_none_iff_forall_ne_some.2 fun _ e => let ⟨e, _, k⟩ := F.colour_eq.1 e; (f.root h).1 e k

theorem on_power (T : V → Frame Ω' G P') (γ b s) : On (sitesOf F.colour T none) (D.power T γ b s) := power_mem _ fun _ _ =>
  On.mono (on_D ..) fun _ m => m.elim (fun m => mem_sitesOf.2 ⟨_, f.colour (.inl rfl), m⟩) fun m => mem_sitesOf.2 ⟨_, f.colour (.inr rfl), m⟩

theorem range (T : V → Frame Ω' G P') (α i) : D.range F T α i ≤ F.space T i ∧ On (F.sites T i) (D.range F T α i) := by
  have sub {e} (m : e ∈ F.edges i) : (T (F.tip e)).sites ⊆ F.sites T i := fun _ k => (F.mem_sites T).2 ⟨e, m, k⟩
  unfold Marks.range; split <;> rename_i z
  · exact ⟨le_rfl, Class.finsetInf _ fun e m => On.mono (on_space _) (sub m)⟩
  have e := (f.pair z).1
  exact ⟨Finset.le_inf (by simp [e]), On.mono (on_D ..) (Set.union_subset (sub (by simp [e])) (sub (by simp [e])))⟩

theorem peak_le (X : Shape G) (m) (l : a ≤ j) (s) {v} (h : v = D.M ∨ v = D.N) :
    S.bound • (F.load v + (((a + ∑ i ∈ s, D.order i : ℕ) : ℝ) • τ • X.γ m).peak) ≤ (T v).width := by
  have := S.bound_pos
  grw [← (f.root h).2, ← X.peak_smul f.pos (X.γ_le m) (add_le_add l (sum_le_sum_of_subset (subset_univ s)))]
  exact le_of_eq (by congr 3; exact Cell.scale_comm ..)

theorem coh_eq (d : Pairwise fun u v => Disjoint (T u).sites (T v).sites) (l : a ≤ b.getD a) (p : D.Steps F T γ α a) (q : D.Steps F T γ α b) {r}
    (x : Choice (F.sites T) (D.range F T α) r) {κ : I → ℝ} (e : ∀ i, κ i * rk (F.space T i) = r i) (fresh : ∀ v i, Disjoint (T v).sites (x.spare i)) (k) :
    D.coh F T γ a b x.sub k = x.meet (D.test F T γ α a b k) (·.2ᶜ) -
      offset κ k (fun p => share (fun v => (T v).space) (D.power T γ (![b, a] p.1) p.2 ⊔ F.rel T p.2)) * rk (joint T) := by
  have key (b s) := F.rk_inf_sub d { x with le i := (x.le i).trans (f.range T α i).1 } e fresh sᶜ (X := D.power T γ b s ⊔ F.rel T s) fun i m =>
    Class.sup _ (On.compl (f.on_power ..) (Disjoint.union_left (by simpa using @(F.room_block d).disjoint i none nofun)
      (Set.disjoint_iUnion₂_right.2 fun v _ => (fresh v i).symm))) (F.rel_off d fresh s i m)
  have le (s) (X : Ω.Sub Unit) : X ⊓ (D.power T γ a s ⊔ F.rel T s) ⊓ (D.power T γ b s ⊔ F.rel T s) = X ⊓ (D.power T γ b s ⊔ F.rel T s) := by
    rw [inf_assoc, inf_of_le_right (sup_le_sup_right (power_le l s) _)]
  replace p := p _ x.le
  have m : D.test F T γ α a b k ⊓ cond x.sub (·.2ᶜ) = .pi fun j : Fin 2 => cycles (fun s => joint T ⊓ sᶜ.inf x.sub ⊓ (D.power T γ a s ⊔ F.rel T s))
      (fun s => D.power T γ b s ⊔ F.rel T s) j k := by
    rw [test, inf_assoc, inf_of_le_right (b := cond x.sub _) (sum_mono fun _ => inf_mono_fun fun i _ => x.le i)]
    simp only [cycles, ← pick_inf]; ext; simp only [Lin.Sub.mem_inf, Lin.Sub.mem_pi, Cube.cond, mem_sum, Prod.forall]; clear * -; grind
  change _ = rk (_ ⊓ cond x.sub _) - _
  rw [m, rk_pi, coh, ← coh_inf p, Cube.coh_eq p (by simpa only [le] using q _ x.le), cycles_inf p, cycles_inf p, Fin.sum_univ_two, sub_sub, pick_inf]
  simp only [offset, sum_filter, Fintype.sum_prod_type, Fin.sum_univ_two, add_mul, sum_mul, inf_left_idem, pick, rk_sum]
  have := rk_joint_pos d
  simp only [le, apply_ite rk, key, share, rk_bot, Lin.Sub.pow_unit, ← joint.eq_1, ite_mul, zero_mul]
  congr! 4 <;> simp only [Matrix.cons_val] <;> field_simp

end Fits

theorem mul_le (s : S.Slides) (f : S.IsFamily T) {a b c d} (inj : Injective ![a, b, c, d]) {β ψ A C : Cell G} (p : S.Small α) (q : S.Small β) (r : S.Small C)
    (w₀ : S.bound • (α.peak + C.peak) ≤ (T a).width) (w₁ : S.bound • (α.peak ⊔ ψ.peak) ≤ (T b).width) (w₂ : S.bound • (β.peak + C.peak) ≤ (T c).width)
    (w₃ : S.bound • (β.peak ⊔ ψ.peak) ≤ (T d).width) (l : A ≤ C) (h : ∀ u c v a w b, (u, c) ∈ C - A → (v, a) ∈ α → (w, b) ∈ β → (w * u * v⁻¹, c + a + b) ∈ ψ) :
    (T a).D (T c) A ⊓ (T b).D (T d) ψ ≤ (T a).D (T b) α ⊔ (T c).D (T d) β ⊔ (T a).D (T c) C := by
  have k := s.mul_le (T := T ∘ ![a, b, c, d]) ⟨fun _ => f.mem _, f.sites.comp_of_injective inj⟩ p q r (fun v => by fin_cases v; exacts [w₀, w₁, w₂, w₃]) l h
  have e : (T ∘ ![a, b, c, d]) 0 = T a ∧ (T ∘ ![a, b, c, d]) 1 = T b ∧ (T ∘ ![a, b, c, d]) 2 = T c ∧ (T ∘ ![a, b, c, d]) 3 = T d := ⟨rfl, rfl, rfl, rfl⟩
  rwa [e.1, e.2.1, e.2.2.1, e.2.2.2] at k

theorem _root_.SteinbergForms.Scalar.Shape.eventually_margin (X : Shape G) (m n : ℕ) : ∀ᶠ W in (𝓝 (1 : G)).smallSets, ∀ᶠ η : ℝ in 𝓝[>] 0,
    ∀ {τ c p q : Width} {a r : ℕ} {u v w : G}, τ.Pos → r ≠ 0 → (u, c) ∈ ((a + r : ℕ) : ℝ) • τ • X.γ m - (a : ℝ) • τ • X.γ m →
      v ∈ W ∧ p.Pos ∧ p ≤ η • (n : ℝ) • τ → w ∈ W ∧ q.Pos ∧ q ≤ η • (n : ℝ) • τ → (w * u * v⁻¹, c + p + q) ∈ (r : ℝ) • τ • X.α m := by
  obtain ⟨δ, δ₀, i⟩ := (X.inside m).exists_between
  obtain ⟨O, o, near⟩ := mem_prod_self_iff.1 (nhds_prod_eq (x := (1 : G)) (y := (1 : G)) ▸
    ((continuous_fst.prodMk continuous_snd.inv).tendsto' (1, 1) 1 (by simp)).eventually i.eventually)
  obtain ⟨θ, θ₀, small⟩ := exists_pos_mul_lt δ₀ (2 * n)
  filter_upwards [eventually_smallSets_subset.2 o] with W sub
  filter_upwards [Ioo_mem_nhdsGT θ₀] with η ⟨_, η₁⟩ τ c p q a r u v w τ₀ z hc hp hq
  have r₁ : (1 : ℝ) ≤ r := Nat.one_le_cast.2 (Nat.pos_of_ne_zero z)
  have r₀ := one_pos.trans_le r₁
  have comm (c : ℝ) : c • τ • X.γ m = τ • c • X.γ m := Cell.scale_comm ..
  rw [comm, comm, ← Cell.scale_sub τ₀, Nat.cast_add] at hc
  replace hc := Cell.scale_mono τ (X.sub_le ..) hc
  rw [← comm] at hc
  have t₀ := τ₀.smul r₀
  have div (y : Width) : y = (r : ℝ) • τ * (y / ((r : ℝ) • τ)) := funext fun j => (mul_div_cancel₀ _ (t₀ j).ne').symm
  rw [Cell.smul_scale r₀] at hc ⊢
  rw [div c, Cell.mul_mem_scale t₀] at hc; rw [div (c + p + q), Cell.mul_mem_scale t₀]
  have k := Cell.mem_lower.1 ((near (a := (w, v)) ⟨sub hq.1, sub hp.1⟩).le (x := (w * u * v⁻¹, _)) (by simpa [mul_assoc] using hc))
  refine Cell.mem_of_le k.2 (fun j => div_pos (add_pos (add_pos ((t₀.mul k.1 j).trans_le ((div c).ge j)) (hp.2.1 j)) (hq.2.1 j)) (t₀ j)) fun j => ?_
  have := τ₀ j
  change (c j + p j + q j) / _ ≤ c j / _ + _
  simp only [add_assoc, add_div (c j), add_le_add_iff_left, max_eq_left δ₀.le, div_le_iff₀ (t₀ j)]
  grw [hp.2.2 j, hq.2.2 j]; simp only [Pi.smul_apply, smul_eq_mul]; grw [← r₁, ← small, η₁]; linarith

theorem _root_.SteinbergForms.Scalar.Shape.eventually_steps (X : Shape G) (m n : ℕ) : ∀ᶠ W in (𝓝 (1 : G)).smallSets, ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ {Ω : Lin} [Tensor Ω]
    [Complete Ω] {P V E I : Type} [MulAction G P] [Fintype V] [Fintype E] [Fintype I] [LinearOrder I] {S : Variety Ω G P} {F : Twigs G V E I}
    {D : Marks V E I} {T τ j}, S.Slides → X.hi.supp ⊆ S.nhd → F.Fits S.toFrames T η ((n : ℝ) • τ) → D.Fits S.toFrames F T W τ j →
      ∀ a : Option ℕ, a.getD 0 ≤ j → D.Steps F T (τ • X.γ m) (τ • X.α m) a := by
  filter_upwards [X.eventually_margin m n] with W margin
  filter_upwards [margin, self_mem_nhdsWithin] with η margin (η₀ : 0 < η) Ω _ _ P V E I _ _ _ _ _ S F D T τ j slides supp f d a l x le
  refine monotone_iff_forall_le_insert.2 fun s i no => le_inf (inf_le_of_left_le (by gcongr; simp)) ?_
  have rel := F.rel_mono T (subset_insert i s)
  obtain _ | a := a
  · simpa only [power, Option.elim, bot_sup_eq] using inf_le_of_right_le rel
  by_cases z : D.order i = 0
  · exact inf_le_of_right_le (sup_le_sup (by simp [power, z]) rel)
  obtain ⟨mem, eM, eN⟩ := d.pair z
  have oR := (d.range T (τ • X.α m) i).2
  have k := sup_inf_pow (On.indep (d.on_power T (τ • X.γ m) a s) oR (by simpa using @(F.room_block f.sites).disjoint none i nofun))
    (On.indep_compl oR (by simpa using F.rel_off f.sites (Q := fun _ => ∅) (by simp) s i (by simpa))).symm
  rw [Lin.Sub.pow_unit] at k
  refine (le_inf inf_le_right (inf_le_of_left_le (inf_le_of_right_le (inf_le_of_le (mem_compl.2 no) (le i))))).trans
    (k.trans_le (sup_le ?_ (inf_le_of_left_le (le_sup_of_le_right rel))))
  have m₁ := (mem _).2 (.inl rfl); have m₂ := (mem _).2 (.inr rfl); have b₀ := S.bound_pos; have τ₀ := d.pos
  have sm {ψ : Cell G} (l : ψ.supp ⊆ S.nhd) : S.Small ψ := ⟨1, 1, .inl (by simpa)⟩
  have tie {e} (k : e ∈ F.edges i) : F.diag T e (F.cell e) ≤ F.rel T (insert i s) :=
    le_sup_of_le (b := e) (by simpa using fun j l => .inl (F.disjoint.eq (not_disjoint_iff.2 ⟨e, l, k⟩))) le_rfl
  have root {e v} (h : v = D.M ∨ v = D.N) (k : F.src e = v) := le_trans (smul_le_smul_of_nonneg_left (add_le_add_left
    ((sum_singleton ..).ge.trans (F.le_load (a := {e}) (v := v) (by simp [k]))) _) b₀.le) (d.peak_le X m l (insert i s) h)
  have leaf {e} (k : e ∈ F.edges i) : S.bound • ((F.cell e).peak ⊔ ((D.order i : ℝ) • τ • X.α m).peak) ≤ (T (F.tip e)).width :=
    (le_inv_smul_iff_of_pos b₀).1 (sup_le ((le_inv_smul_iff_of_pos b₀).2 (f.toWide.peak_le e).2) (((congrArg _ (Cell.scale_comm ..)).trans_le
      (X.peak_smul τ₀ (X.le_hi m) le_rfl)).trans ((le_inv_smul_iff_of_pos b₀).2 (d.wide k))))
  have inj : Injective ![D.M, F.tip (D.fst i), D.N, F.tip (D.snd i)] := by
    have := F.injective.ne (ne_of_apply_ne F.src (eM ▸ eN ▸ d.ne))
    simp [← List.nodup_ofFn, this, d.ne, (d.root (.inr rfl)).1, fun e => ((d.root (.inl rfl)).1 e).symm, fun e => ((d.root (.inr rfl)).1 e).symm]
  have t₁ := tie m₁; have t₂ := tie m₂
  simp only [Forest.diag, eM, eN] at t₁ t₂
  simp only [range, z, ite_false, power, Option.elim]
  refine (mul_le slides f.1.1 inj (f.small _) (f.small _) (sm (by grw [Cell.supp_smul_subset, Cell.supp_scale_subset, X.γ_le, supp]))
    (root (.inl rfl) eM) (leaf m₁) (root (.inr rfl) eN) (leaf m₂) (Cell.smul_le_smul (by simp [no]) _) ?_).trans
      (sup_le (le_sup_of_le_right (sup_le t₁ t₂)) le_sup_left)
  have thin {e v p} (k : e ∈ F.edges i) (h : (v, p) ∈ F.cell e) : v ∈ W ∧ p.Pos ∧ p ≤ η • (n : ℝ) • τ :=
    ⟨d.supp (F.subset i k) (Cell.mem_supp h), Cell.pos h, by grw [Cell.le_peak h, (f.peak_le (F.subset i k)).1, f.width_le]⟩
  rw [sum_insert no, add_comm (D.order i), ← add_assoc]
  exact fun u c v p w q x y t => margin τ₀ z x (thin m₁ y) (thin m₂ t)

variable {c ε : ℝ} {k : ℕ}

theorem CohLe.eventually (h : D.CohLe F T γ α a b k c) (f : D.Fits S.toFrames F T W τ j) (d : Pairwise fun u v => Disjoint (T u).sites (T v).sites)
    (l : a ≤ b.getD a) (p : D.Steps F T γ α a) (q : D.Steps F T γ α b) {K : SubField Ω} (u : K (joint T)) (r : ∀ i, K (D.range F T α i))
    (v : ∀ s, K (F.rel T s) ∧ K (D.power T γ a s) ∧ K (D.power T γ b s)) (e : 0 < ε) :
    ∀ᶠ x : Choice (F.sites T) (D.range F T α) (F.jets T) in Choice.general K, D.coh F T γ a b x.sub k ≤ c + ε := by
  have mem (C : Class Ω) (u : C (joint T)) (r : ∀ i, C (D.range F T α i)) (v : ∀ s, C (F.rel T s) ∧ C (D.power T γ a s) ∧ C (D.power T γ b s)) :
      C (D.test F T γ α a b k) := C.inf (C.pi fun _ => C.inf (Cube.sum_mem C fun s => by split; exacts [C.inf u (C.sup (v s).2.1 (v s).1), C.bot])
    (C.comap (Cube.sum_mem C fun s => C.sup (v s).2.2 (v s).1))) (cond_mem C fun _ i _ => r i)
  obtain ⟨y, fresh, le⟩ := h _ (half_pos e)
  have o {i u v ψ} : On (y.spare i)ᶜ ((T u).D (T v) ψ) := On.compl (on_D ..) ((fresh _ i).union_left (fresh _ i)).symm
  filter_upwards [Choice.eventually_meet_le_of_cond { F.room d with on_space i := (f.range T α i).2 } (mem K.toClass u r v) inf_le_right y
    (fun i => mem _ (Class.finsetInf _ fun v _ => On.compl (T v).on_space (fresh v i).symm) (fun j => On.compl (f.range T α j).2 (y.fresh j i).symm)
      fun s => ⟨F.rel_mem T _ fun _ _ => o, power_mem _ fun _ _ => o, power_mem _ fun _ _ => o⟩) (half_pos e),
    Choice.eventually_fresh (Set.countable_iUnion fun v => (T v).countable)] with x m g
  have r : ∀ i, F.ratio T 1 i * rk (F.space T i) = F.jets T i := by simpa using F.ratio_mul d 1
  rw [f.coh_eq d l p q y r fresh] at le
  rw [f.coh_eq d l p q x r fun v i => Set.disjoint_iUnion_left.1 (g i) v]; linarith

theorem CohLe.of_like [IsRich Ω] [IsRich Ω'] [IsAddTorsionFree Ω.M] {S' : Variety Ω' G P'} (like : S'.Like S) {T'} (wide : F.Wide S'.toFrames T')
    (f : D.Fits S'.toFrames F T' W τ (b.getD a)) (l : a ≤ b.getD a) {X : Shape G} {m} (st : ∀ j, D.Steps F T' (τ • X.γ m) (τ • X.α m) (![b, a] j))
    (h : ∀ (t : Width) T, t.Pos → S.IsFamily T → (∀ v, (T v).width = t * (T' v).width) → letI F := F.withCells (t • F.cell ·)
      D.Fits S.toFrames F T W (t * τ) (b.getD a) ∧ (∀ j, D.Steps F T (t • τ • X.γ m) (t • τ • X.α m) (![b, a] j)) ∧
        D.CohLe F T (t • τ • X.γ m) (t • τ • X.α m) a b k (c * rk (joint T))) : D.CohLe F T' (τ • X.γ m) (τ • X.α m) a b k (c * rk (joint T')) := by
  intro ε pos
  have j := rk_joint_pos wide.sites; have b₀ := S'.bound_pos.le
  obtain ⟨δ, δ₀, small⟩ := exists_pos_mul_lt pos (3 * rk (joint T'))
  have comm (c : ℝ) (t : Width) (ψ : Cell G) : c • t • τ • ψ = t • c • τ • ψ := Cell.scale_comm ..
  let Y (p : Fin 2 × Finset I) : Expr G Unit S'.bound (fun v => (T' v).width) .univ :=
    ⟨fun T t => D.power T (t • τ • X.γ m) (![b, a] p.1) p.2 ⊔ (F.withCells (t • F.cell ·)).rel T p.2, fun M g e inj w => by
      simp only [Cell.one_scale]
      refine M.sup ?_ (M.finsetSup (s := F.present p.2) fun a _ =>
        M.D (ψ := F.cell a) (inj.ne (F.src_ne a)) (e ▸ w _ ▸ (wide.peak_le a).1) (e ▸ w _ ▸ (wide.peak_le a).2))
      cases h : ![b, a] p.1 with
      | none => exact M.bot
      | some n =>
        have k {v} (o) := (smul_le_smul_of_nonneg_left (le_add_of_nonneg_left (F.load_nonneg v)) b₀).trans
          (f.peak_le X m (a := n) (by revert h; generalize p.1 = j; fin_cases j <;> simp_all +contextual [eq_comm (b := n)]) p.2 o)
        simpa only [power, Option.elim, comm] using M.D (inj.ne f.ne) (e ▸ w _ ▸ k (.inl rfl)) (e ▸ w _ ▸ k (.inr rfl)),
      fun t g e => by cases ![b, a] p.1 <;> simp [power, Twigs.rel, Forest.diag, ← e _ trivial, D_move]⟩
  let N (i) : Expr G Unit S'.bound (fun v => (T' v).width) .univ := ⟨fun T t => D.range F T (t • τ • X.α m) i, fun M g e inj w => by
    simp only [Cell.one_scale]; simp only [range, comm]; split <;> rename_i z
    · exact M.finsetInf fun _ _ => M.space _
    obtain ⟨mem, p, q⟩ := f.pair z
    have k {e} (o) := (smul_le_smul_of_nonneg_left ((congrArg _ (Cell.scale_comm (fun _ => D.order i) τ _)).trans_le (X.peak_smul f.pos (X.le_hi m) le_rfl))
      b₀).trans (f.wide ((mem e).2 o))
    exact M.D (inj.ne (F.injective.ne (ne_of_apply_ne F.src (p ▸ q ▸ f.ne)))) (e ▸ w _ ▸ k (.inl rfl)) (e ▸ w _ ▸ k (.inr rfl)),
    fun t g e => by simp [range, apply_ite (perm g ·), Twigs.space, ← e _ trivial, D_move]⟩
  have one : F.withCells ((1 : Width) • F.cell ·) = F := by simp only [Cell.one_scale]
  let o := offset (F.ratio T' 1) k fun p => share (fun v => (T' v).space) ((Y p).val T' 1)
  have key := Twigs.MeetLe.of_like (F := F) (κ := F.ratio T' 1) (c := c + o + 2 * δ) like wide.1 N
    ⟨fun T t => D.test (F.withCells (t • F.cell ·)) T (t • τ • X.γ m) (t • τ • X.α m) a b k, fun M g e inj w => M.inf (M.pi fun _ => M.inf
      (M.inter fun s => M.comap _ (by dsimp only; split; exacts [M.inf (M.finsetInf fun _ _ => M.space _) ((Y (1, s)).parallel M e inj w), M.bot]))
      (M.comap _ (M.inter fun s => M.comap _ ((Y (0, s)).parallel M e inj w)))) (M.inter fun _ => M.comap _ (M.finsetInf fun i _ => (N i).parallel M e inj w)),
      fun t g e => by
        have r (j s) := (Y (j, s)).map_perm t g e; have n (i) := (N i).map_perm t g e
        simp only [Y, N, Fin.forall_fin_two, Matrix.cons_val] at r n
        simp [-Hom.map_sup, test, cycles, pick, Cube.cond, Cube.sum, r, n, apply_ite (perm g ·), joint, ← fun v => congrArg Frame.space (e v trivial)]⟩ Y
    (fun T t => ⟨inf_le_inf_right _ fun _ m => Lin.Sub.mem_pow.2 fun a => (mem_sum.1 (mem_pick.1 (Lin.Sub.mem_pi.1 m a.1).1).1 a.2).1, f.range T _⟩)
    (O := {a | offset (F.ratio T' 1) k a < o + δ}) ((isOpen_lt (by unfold offset; fun_prop) continuous_const).mem_nhds (lt_add_of_pos_right _ δ₀)) δ₀
    fun t T q fam w near => by
      have j := rk_joint_pos fam.sites
      obtain ⟨f, st, h⟩ := h t T q fam w
      obtain ⟨x, fresh, le⟩ := h _ (mul_pos δ₀ j)
      have r : ∀ i, F.ratio T' 1 i * rk (F.space T i) = (F.withCells (t • F.cell ·)).jets T i := by
        simpa [Twigs.ratio, w, Cell.area_scale q, G.vol_mul, mul_div_mul_left _ _ (G.vol_pos q).ne'] using! (F.withCells (t • F.cell ·)).ratio_mul fam.sites 1
      rw [f.coh_eq fam.sites l (st 1) (st 0) x r fresh, sub_le_iff_le_add] at le
      exact ⟨{ x with rk_sub i := (x.rk_sub i).trans (r i).symm }, fresh, le.trans (by linarith [mul_lt_mul_of_pos_right near.out j])⟩
  simp only [N, o, Y, one] at key
  rw [Cell.one_scale, Cell.one_scale] at key
  obtain ⟨x, fresh, le⟩ := key
  exact ⟨{ x with rk_sub i := (x.rk_sub i).trans (by simpa using F.ratio_mul wide.sites 1 i) }, fresh,
    (f.coh_eq wide.sites l (st 1) (st 0) x (fun _ => rfl) fresh k).trans_le (by linarith)⟩

end SteinbergForms.Scalar.Marks
