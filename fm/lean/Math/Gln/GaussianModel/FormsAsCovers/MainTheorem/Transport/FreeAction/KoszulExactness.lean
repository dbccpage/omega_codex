import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.FreeAction.TwistedGrading
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.Modules.AmpleDegreeAxes

noncomputable section
namespace FormsAsCovers.Summit.Transport
open CategoryTheory GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Toeplitz Finset Tests.Filtration
open Summit.Model (dim Matrices IsExactAt)
open Summit.Model.Over hiding IsOver loss thin
open Summit.Model.Matrices (glue)
open RamanujanBound (Axes Koszul.sign)

local notation "I" => ℕ × ℕ × ℕ

variable {P α β ι : Type} [Divisors P] [Fintype α] [Fintype β] [Fintype ι] {d n₀ : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {M : Y.Mod H} {g : P → ℝ}

theorem rank_le_of_dvd {F : Type} [OpField F] {a b : F} : a ∣ b → ‖b‖ ≤ ‖a‖ := by rintro ⟨c, rfl⟩; exact rank_mul_le_left ..

omit [Fintype β] in
theorem mapRank_le_comp {K : Type} [OpField K] {U V : α → ModuleCat.{0} Kᵐᵒᵖ} {W : β → ModuleCat.{0} Kᵐᵒᵖ} [∀ i, IsLat K (U i)] [∀ i, IsLat K (V i)] (v : ∀ i, U i ⟶ V i)
    (u : ∀ j i, V i ⟶ W j) : mapRank u ≤ ∑ i, (Rk ⊤ (v i).hom.range).toReal + mapRank fun j i => v i ≫ u j i := by
  let f := LinearMap.pi fun j => ∑ i, (u j i).hom ∘ₗ .proj (φ := (V ·)) i
  have fin i (_ : i ∈ univ) : Rk ⊤ (v i).hom.range ≠ ⊤ := Rk_ne_top Module.Finite.fg_top _
  rw [← ENNReal.toReal_sum fin]
  refine ENNReal.toReal_le_add ((Rk.triangle f.range ((Submodule.pi .univ fun i => (v i).hom.range).map f) ⊥).trans (add_le_add ?_ (Rk.mono_left ?_)))
    (ENNReal.sum_ne_top.2 fin) (Rk_ne_top (Submodule.fg_range _) _)
  · rw [← Rk.pi, Submodule.pi_top, ← Submodule.map_top]; exact Rk.map_le ..
  · rintro _ ⟨x, m, rfl⟩
    choose y e using fun i => m i trivial
    exact ⟨y, by ext; simp [f, ← e]⟩

variable (Y) in
abbrev always : Y.Fn →ₒ Y.flat.Fn := (UltraPower.diag late).comp ((UltraPower.diag late).comp (UltraPower.diag late))

theorem always_mem {z} : z ∈ Y.secs g → always Y z ∈ Y.wide.sec g := by rintro ⟨s, m, rfl⟩; exact steady_mem m

theorem emb_mem (c) (a : Deg H) : always Y (emb Y.C Y.Fn c) ∈ Y.wide.sec ↑(a - a) := by rw [sub_self]; exact always_mem (emb_const_mem_sections c)

variable (L : Flat fun _ => M) (a a' : α → Deg H) (b : β → Deg H)

def wideRank (z : β → α → Y.flat.Fn) : ℝ := Mx.rk (glue fun j i => L.limit.act (a i) (b j) (z j i))

variable {a a' b}

theorem wideRank_mul {z : β → α → Y.flat.Fn} {u v} (m : ∀ j i, z j i ∈ Y.wide.sec ↑(b j - a i)) (p : ∀ j, u ∈ Y.wide.sec ↑(b j - b j))
    (q : ∀ i, v ∈ Y.wide.sec ↑(a i - a' i)) : wideRank L a' b (fun j i => u * z j i * v) ≤ wideRank L a b z := by
  simpa only [L.limit.mul (m _ _) (p _), L.limit.mul (q _) (Y.wide.mul_mem_sub (m _ _) (p _)), wideRank] using
    Matrices.rk_glue_le (fun j => L.limit.act (b j) (b j) u) (fun j i => L.limit.act (a i) (b j) (z j i)) fun i => L.limit.act (a' i) (a i) v

theorem wideRank_eq {z : β → α → Y.flat.Fn} (m : ∀ j i, z j i ∈ Y.wide.sec ↑(b j - a i)) :
    wideRank L a b z = mapRank fun j i => L.wide.act (a i) (b j) (Y.wide.of (b j - a i) (z j i)) := by
  rw [L.limit.of_module.mapRank_eq, funext₂ fun j i => L.limit.of_module.mat_act (m j i), wideRank]

theorem mapRank_flat {z : β → α → Y.flat.Ring} (m : ∀ j i, z j i ∈ Y.flat.all.sec ↑(b j - a i)) :
    mapRank (fun j i => mul L.mod (a i) (b j) (z j i)) = wideRank L a b fun j i => Y.flat.fn (z j i) := by
  rw [wideRank_eq L fun j i => fn_mem_wideSec (m j i)]; exact congrArg mapRank (funext₂ fun j i => (Y.flatMap H).res_act L.wide (m j i))

theorem Twist.mapRank_eq (T : Twist Y) {z : β → α → T.base.Ring} (m : ∀ j i, z j i ∈ T.base.all.sec ↑(b j - a i)) :
    mapRank (fun j i => mul (T.mod L) (a i) (b j) (z j i)) = wideRank L a b fun j i => T.ring (z j i) := by
  rw [(T.matrices L).of_module.mapRank_eq, funext₂ fun j i => (T.matrices L).of_module.mat_act (m j i), wideRank,
    ← T.rk_values (glue fun j i => L.limit.act (a i) (b j) (T.ring (z j i)))]
  exact congrArg Mx.rk rfl

theorem wideRank_le {z : β → α → Y.flat.Fn} {v} (m : ∀ j i, z j i ∈ Y.wide.sec ↑(b j - a i)) (q : ∀ i, v ∈ Y.wide.sec ↑(a i - a' i)) :
    wideRank L a b z ≤ ∑ i, (dim M (a i) - Mx.rk (L.limit.act (a' i) (a i) v)) + wideRank L a' b fun j i => z j i * v := by
  have h := L.limit.of_module
  have e i : (Rk ⊤ (L.wide.act (a' i) (a i) (Y.wide.of (a i - a' i) v)).hom.range).toReal = dim M (a i) - Mx.rk (L.limit.act (a' i) (a i) v) := by
    rw [Summit.Model.coker_eq (M := L.wide) (b := a i) (Rk_ne_top (Module.Finite.fg_top (M := L.wide.obj (a i))) _), ← Summit.Model.reach_one, h.reach (q i), h.reach (Y.wide.one_mem_sub _), rk_act_one]
  rw [wideRank_eq L m, wideRank_eq L fun j i => Y.wide.mul_mem_sub (q i) (m j i), ← funext e, ← funext₂ fun j i => act_of L.wide (q i) (m j i)]
  exact mapRank_le_comp (U := fun i => L.wide.obj (a' i)) (V := fun i => L.wide.obj (a i)) ..

theorem tendsto_wideRank {z : I → β → α → Y.Fn} (m : ∀ q j i, z q j i ∈ Y.secs ↑(b j - a i)) :
    Tendsto (fun q => wideRank L a b fun j i => always Y (z q j i)) tripleUltrafilter (𝓝 (wideRank L a b fun j i => mk₃ (z · j i))) := by
  choose s m e using m
  have (f : I → I) : Tendsto (fun q => Mx.rk (glue fun j i => (L.term q).act (a i) (b j) (s (f q) j i))) tripleUltrafilter (𝓝 (wideRank L a b fun j i => mk₃ fun q => z (f q) j i)) := by
    rw [wideRank, show (glue fun j i => L.limit.act (a i) (b j) (mk₃ fun q => z (f q) j i)) =
      Summit.Model.limitMatrix fun q => glue fun j i => (L.term q).act (a i) (b j) (s (f q) j i) from ?_]
    · exact Summit.Model.tendsto_limitMatrix _
    simp only [← e]
    exact congrArg glue (funext₂ fun j i => L.act_seq (a := a i) (b := b j) (s := fun q => s (f q) j i) fun q => m (f q) j i)
  have k q q' : Mx.rk (glue fun j i => (L.term q).act (a i) (b j) (s q' j i)) = mapRank fun j i => mul M (a i) (b j) (s q' j i) := by
    rw [(L.of q).mapRank_eq, funext₂ fun j i => (L.of q).mat_act (a := a i) (b := b j) (m q' j i)]
  simp only [k] at this
  exact (this id).congr fun q => tendsto_nhds_unique tendsto_const_nhds (this fun _ => q)

omit [Fintype ι] in
theorem act_sum {a b : Deg H} {z : ι → Y.flat.Fn} (m : ∀ k, z k ∈ Y.wide.sec ↑(b - a)) (s : Finset ι) : L.limit.act a b (∑ k ∈ s, z k) = ∑ k ∈ s, L.limit.act a b (z k) := by
  simpa only [AddMonoidHom.mk'_apply, AddSubmonoidClass.coe_finsetSum] using map_sum (AddMonoidHom.mk' (fun z : Y.wide.sec ↑(b - a) => L.limit.act a b z) fun x y => L.limit.add x.2 y.2) (fun k => ⟨z k, m k⟩) s

theorem wideRank_slide {E : Type} [AddCommGroup E] [DecidableEq E] [Module ℚ E] {A Φ : Finset E} {ε} (h : IsFolner A Φ ε) (l : ε ≤ 1) (ne : Φ.Nonempty)
    (κ : Matrix Φ Φ ℚ →+* Y.C) {w : ι → E} (mem : ∀ k, w k ∈ A) (plain : ∀ j, Summit.Model.Over.IsOver M (b j)) {z : ι → β → α → Y.Fn} (m : ∀ k j i, z k j i ∈ Y.secs ↑(b j - a i)) :
    (1 - ε) * wideRank L a b (fun j i => always Y (∑ k, z k j i)) ≤ wideRank L a b fun j i => always Y (∑ k, ev (z k j i) * emb Y.C Y.Fn (od (κ (slide Φ (w k))))) := by
  classical
  have even k j i : always Y (ev (z k j i)) ∈ _ := always_mem (move_mem_sections_of_mem _ (m k j i))
  let B k := glue fun j i => L.limit.act (a i) (b j) (always Y (ev (z k j i)))
  let μ : Y.C →+* Y.flat.C := (ev.comp (mk₃.comp (Pi.constRingHom ..))).comp od
  have smul c k : glue (fun j i => L.limit.act (a i) (b j) (always Y (ev (z k j i)) * always Y (emb Y.C Y.Fn (od c)))) = μ c • B k :=
    congrArg glue (funext₂ fun j i => show _ = μ c • L.limit.act (a i) (b j) (always Y (ev (z k j i))) by
      rw [((map_oddEmbedding (emb Y.C Y.Fn) c ▸ commute_evenEmbedding_oddEmbedding (z k j i) _ :).map (always Y)).eq, ← L.limit.mul (even k j i) (emb_mem _ (b j)),
        show always Y (emb Y.C Y.Fn (od c)) = emb Y.flat.C Y.flat.Fn (mk₃ fun _ => od c) from (emb_mk₃ fun _ => od c).symm, L.act_const fun _ => plain j, Matrix.smul_mul, L.limit.one_mul (even k j i)]; rfl)
  have sum {z : ι → β → α → Y.flat.Fn} (m : ∀ k j i, z k j i ∈ Y.wide.sec ↑(b j - a i)) :
      wideRank L a b (fun j i => ∑ k, z k j i) = Mx.rk (∑ k, glue fun j i => L.limit.act (a i) (b j) (z k j i)) :=
    congrArg Mx.rk (Matrix.ext fun _ _ => by simp only [glue, Matrix.of_apply, act_sum L (m · _ _), Matrix.sum_apply])
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.2 l)) ((h.le_rk ne (μ.comp κ) mem B fun x =>
    ⟨.blockDiagonal' fun i => L.limit.act (a i) (a i) (always Y (emb Y.C Y.Fn (od (κ x)))), fun k =>
      (Matrices.glue_mul ..).symm.trans (by simp only [L.limit.mul (emb_mem _ _) (even _ _ _), smul]; rfl)⟩).trans_eq ?_)
  · have fin := Set.finite_range fun p : β × α => ∑ k, z k p.1 p.2
    obtain ⟨g, copy⟩ := exists_copy TestsBoundedBy.even fin.countable
    obtain ⟨θ, swap⟩ := exists_swap (K := Y.C) g fin
    rw [← sum even]
    refine le_of_eq_of_le (congrArg _ (funext₂ fun j i => ?_)) (wideRank_mul L (fun j i => sum_mem fun k _ => even k j i) (fun _ => emb_mem (Y := Y) θ⁻¹.1 _) fun _ => emb_mem θ.1 _)
    rw [← map_sum, ← map_sum, show ev (∑ k, z k j i) = _ from (copy _ ⟨(j, i), rfl⟩).trans (swap _ ⟨(j, i), rfl⟩), ← map_mul, ← map_mul]
    simp only [mul_assoc, ← map_mul (emb Y.C Y.Fn), θ.inv_mul, map_one, mul_one]
    rw [← mul_assoc, ← map_mul, θ.inv_mul, map_one, one_mul]
  · simp only [map_sum, map_mul, sum fun k j i => Y.wide.mul_mem_sub (emb_mem (od (κ (slide Φ (w k)))) _) (even k j i), smul]; rfl

variable (X) in
abbrev Coefficients : Type := ∀ n, X.E n → ℕ → X.k

variable (Y) in
def toric (s : ∀ n, Finset (X.E n)) : Coefficients X →+ Y.Ring :=
  .mk' (fun c n => ∑ φ ∈ s n, UltraPower.diag late (Y.change.hom ((X.chart n).x φ)) * emb _ _ (UltraPower.map late Y.change.j (.mk late (c n φ))))
    fun _ _ => funext fun _ => by simp only [Pi.add_apply (M := fun n => X.E n → ℕ → X.k), Pi.add_apply (M := fun _ => ℕ → X.k), map_add, mul_add, sum_add_distrib]; rfl

variable {s : ∀ n, Finset (X.E n)} {Q : ∀ n, Val (X.E n) → ℝ}

theorem toric_eq (c) : toric Y s c = fun n => .mk late fun k => ∑ φ ∈ s n, Y.change.hom ((X.chart n).x φ) * emb Y.K Y.F (Y.change.j (c n φ k)) := funext fun n => by
  rw [← sum_fn, map_sum]; exact sum_congr rfl fun _ _ => by rw [UltraPower.map_mk, emb_mk]; exact (map_mul (UltraPower.mk late) ..).symm

variable (near : X.Near g Q) (le : ∀ n, ∀ φ ∈ s n, ∀ G : Val _, G φ ≤ Q n G)

include near le in
theorem toric_mem (Y : X.Over) (c) : toric Y s c ∈ Y.all.sec g := (Tests.Tower.mem_sec (T := Y.tower) near).2 <| .of_mem fun n => sum_mem fun φ m =>
  (Y.variety n).𝒜_mono (add_zero _).le ((Y.variety n).mul_mem ((Y.variety n).unit_mem (le n φ m)) ((Y.variety n).const_mem _))

include near le in
theorem exists_numerators {U} (big : X.IsBig U) {C : Set Y.Fn} (count : C.Countable) : ∃ (σ y : I → Y.Fn) (t : ∀ q : I, X.E q.1 → Y.Fn), IsUnit (mk₃ σ) ∧
    Tendsto (‖y ·‖) tripleUltrafilter (𝓝 0) ∧ ∀ q, σ q ∈ Y.secs U ∧ (∀ c ∈ C, Commute c (σ q)) ∧ ∀ φ ∈ s q.1, t q φ ∈ Y.secs (g + U) ∧ y q ∣ σ q * ground Y ((X.chart q.1).x φ) - t q φ := by
  obtain ⟨δ, h⟩ := Summit.Model.Tiny.exists (p := fun q ε => ∃ σ y : Y.Fn, 1 - ε ≤ ‖σ‖ ∧ ‖y‖ ≤ ε ∧ σ ∈ Y.secs U ∧ (∀ c ∈ C, Commute c σ) ∧
      ∀ φ ∈ s q.1, ∃ t ∈ Y.secs (g + U), y ∣ σ * ground Y ((X.chart q.1).x φ) - t)
    (fun _ => ⟨0, 1, by simp, by simp, zero_mem _, by simp, fun _ _ => ⟨0, zero_mem _, one_dvd _⟩⟩) fun ε p => by
      obtain ⟨⟨δ, z, h⟩, T, c, lies⟩ := And.intro (Y.terms_cleared near.1 big.convex big.pos p) (exists_lies_all count)
      filter_upwards [Summit.tendsto_stage.eventually (near.3 δ z)] with q l
      have := (Y.variety q.1).one_mem_sections (eventually_monomials (Y.variety q.1).toPads (h _ _ (near.2 q.1) fun p => sub_le_iff_le_add'.1 (le_of_abs_le (l p))))
        _ (s q.1).finite_toSet (le _)
      obtain ⟨σ, m, off, y, u, v, h⟩ := IsCleared.fresh this ((((s q.1).finite_toSet.image _).mul (Set.finite_singleton 1)).image _).countable c
      refine ⟨σ, y, u, v, m, fun c m => Apart.commute ⟨_, lies c m, off⟩, fun φ m => ?_⟩
      obtain ⟨t, m, w, k, e⟩ := Submodule.mem_sup.1 (h (ground Y ((X.chart q.1).x φ)) ⟨_, ⟨_, ⟨φ, m, rfl⟩, 1, rfl, mul_one _⟩, rfl⟩)
      exact ⟨t, m, by rwa [← e, add_sub_cancel_left]⟩
  choose! σ y u v m c t h using h
  exact ⟨σ, y, t, isUnit_iff_rank.2 ((Laurent.rank_le_one _).antisymm (by simpa using le_of_tendsto_of_tendsto' (δ.2.2.const_sub 1) (tendsto_mk₃ σ) u)),
    squeeze_zero (by simp) v δ.2.2, fun q => ⟨m q, c q, h q⟩⟩

variable {S : Grading X n₀} (T : S.Twisted Y) (big : X.IsBig H) (thick : AreUniformlyThick tripleUltrafilter.toFilter fun _ => M)

variable (Y) in
abbrev constant (c : X.k) : Y.Fn := emb Y.C Y.Fn (Y.full.change.j c)

theorem flat_toric (c) : Y.flat.fn (toric Y.flat s c) = mk₃ fun q => ∑ φ : s q.1, ground Y ((X.chart q.1).x φ) * constant Y (c q.1 φ q.2.1) := by
  rw [toric_eq]
  refine congrArg (UltraPower.mk late) (funext fun n => congrArg (UltraPower.mk late) (funext fun k => ?_))
  change _ = UltraPower.diag late (∑ φ : s n, ground Y ((X.chart n).x φ) * constant Y (c n φ k))
  rw [map_sum, ← sum_coe_sort]
  exact sum_congr rfl fun φ _ => .trans (congrArg _ (emb_mk fun _ => Y.full.change.j (c n φ k))) (map_mul (UltraPower.diag late) ..).symm

theorem Grading.Twisted.ring_toric (c) : T.ring (toric T.base s c) = mk₃ fun q => ∑ φ : s q.1,
    ev (ground Y ((X.chart q.1).x φ) * constant Y (c q.1 φ q.2.1)) * emb Y.C Y.Fn (od (T.shifts.κ q.2.2 (slide _ (S.exp q.1 φ)))) := by
  rw [toric_eq]
  refine T.ring_eq fun n k => ?_
  dsimp only
  refine .trans ?_ (congrArg _ (sum_fn univ fun (φ : s n) j =>
    ev (ground Y ((X.chart n).x φ) * constant Y (c n φ k)) * emb Y.C Y.Fn (od (T.shifts.κ j (slide _ (S.exp n φ))))))
  rw [map_sum, map_sum, ← sum_coe_sort]
  refine sum_congr rfl fun φ _ => ?_
  rw [map_mul, (T.scalar n φ).terms, T.const, T.even, T.same, show Y.flat.change.j (c n φ k) = UltraPower.mk late fun _ => Y.full.change.j (c n φ k) from rfl, move_mk, emb_mk, ← map_mul]
  refine congrArg _ (funext fun j => show _ * emb Y.C Y.Fn (ev _) = _ from ?_)
  simp only [map_mul, map_oddEmbedding, map_ev]; exact (commute_evenEmbedding_oddEmbedding ..).symm.right_comm _

include near le big thick in
theorem Grading.Twisted.mapRank_le {c : β → α → Coefficients X} (deg : ∀ j i, g ≤ (b j - a i).1 ∨ c j i = 0) (plain : ∀ j, Summit.Model.Over.IsOver M (b j)) :
    mapRank (fun j i => mul L.mod (a i) (b j) (toric Y.flat s (c j i))) ≤ mapRank fun j i => mul (T.mod L) (a i) (b j) (toric T.base s (c j i)) := by
  have mem (Y : X.Over) j i : toric Y s (c j i) ∈ Y.all.sec ↑(b j - a i) := (deg j i).elim (Y.sec_le · (toric_mem near le ..)) fun e => by rw [e, map_zero]; exact zero_mem _
  rw [mapRank_flat L (mem _), T.mapRank_eq L (mem _)]
  generalize e : wideRank L a b (fun j i => Y.flat.fn (toric Y.flat s (c j i))) = x
  refine le_of_tendsto (((by fun_prop : Continuous fun ε => (1 - ε) * (x - Fintype.card α * ε)).tendsto' 0 x (by simp)).mono_left (nhdsWithin_le_nhds (s := .Ioi 0))) ?_
  filter_upwards [Ioc_mem_nhdsGT one_pos] with ε ⟨p, one⟩
  choose η η0 onto using fun i => exists_onto L big thick (a i) p
  obtain ⟨δ, small, z : 0 < δ⟩ := ((eventually_all.2 fun i => Ioc_mem_nhdsGT (η0 i)).and self_mem_nhdsWithin).exists
  obtain ⟨σ, y, t, unit, null, h⟩ := exists_numerators (Y := Y) near le (big.smul z) (Set.countable_range fun k : β × α × Σ q : I, s q.1 => constant Y (c k.1 k.2.1 _ k.2.2.2.1 k.2.2.1.2.1))
  have wide {σ : I → Y.Fn} (m : ∀ q, σ q ∈ Y.secs (δ • H.1)) : mk₃ σ ∈ Y.wideSec (δ • H.1) := by
    choose s m e using m; exact funext e ▸ (NearSection₂.of_mem big m).mem big (big.smul z).convex
  let A (q : I) (φ : s q.1) j i := t q φ * constant Y (c j i q.1 φ q.2.1)
  have sec q φ j i : A q φ j i ∈ Y.secs ↑(b j - lower (a i) δ) := by
    obtain l | e := deg j i
    · obtain ⟨u, m, e⟩ := ((h q).2.2 φ φ.2).1
      exact Submodule.smul_mem _ (MulOpposite.op (Y.full.change.j _)) ⟨u, Y.sec_le (by rw [sub_lower]; exact add_le_add l le_rfl) m, e⟩
    · simp [A, e, constant]
  have close q (φ : s q.1) j i : y q ∣ ground Y ((X.chart q.1).x φ) * constant Y (c j i q.1 φ q.2.1) * σ q - A q φ j i := by
    rw [((h q).2.1 (constant Y (c j i q.1 φ q.2.1)) ⟨(j, i, ⟨q, φ⟩), rfl⟩).right_comm, ← sub_mul, show ground Y ((X.chart q.1).x φ) * σ q = _ from (Y.full.variety q.1).commute_x φ (σ q)]
    exact ((h q).2.2 φ φ.2).2.mul_right _
  have first := wideRank_le L (a' := fun i => lower (a i) δ) (fun j i => fn_mem_wideSec (mem _ j i)) fun i => (sub_lower_self (a i) δ).symm ▸ wide (h · |>.1)
  have second := wideRank_mul L (a' := fun i => lower (a i) δ) (fun j i => T.ring_mem (mem _ j i)) (fun _ => Y.wide.one_mem_sub _)
    fun i => (sub_lower_self (a i) δ).symm ▸ wide (σ := (ev <| σ ·)) fun q => move_mem_sections_of_mem _ (h q).1
  have left j i : Y.flat.fn (toric Y.flat s (c j i)) * mk₃ σ = mk₃ fun q => ∑ φ, A q φ j i := by
    rw [flat_toric, ← map_mul]
    refine mk₃_eq_iff.2 (squeeze_zero (by simp) (fun q => rank_le_of_dvd ?_) null)
    rw [Pi.mul_apply, sum_mul, ← sum_sub_distrib]; exact dvd_sum fun φ _ => close ..
  have right j i : 1 * T.ring (toric T.base s (c j i)) * mk₃ (ev <| σ ·) = mk₃ fun q => ∑ φ, ev (A q φ j i) * emb Y.C Y.Fn (od (T.shifts.κ q.2.2 (slide _ (S.exp q.1 φ)))) := by
    rw [one_mul, T.ring_toric, ← map_mul]
    refine mk₃_eq_iff.2 (squeeze_zero (by simp) (fun q => (rank_le_of_dvd ?_).trans (norm_ev (y q)).le) null)
    rw [Pi.mul_apply, sum_mul, ← sum_sub_distrib]
    exact dvd_sum fun φ _ => by rw [map_oddEmbedding, (commute_evenEmbedding_oddEmbedding (σ q) _).symm.right_comm, ← sub_mul, ← map_mul, ← map_sub]; exact (map_dvd ev (close ..)).mul_right _
  have mid := le_of_tendsto_of_tendsto ((tendsto_wideRank L fun q j i => sum_mem (t := univ) fun φ _ => sec q φ j i).const_mul (1 - ε))
    (tendsto_wideRank L (z := fun q j i => ∑ φ, ev (A q φ j i) * emb Y.C Y.Fn (od (T.shifts.κ q.2.2 (slide _ (S.exp q.1 φ)))))
      fun q j i => sum_mem fun φ _ => Submodule.smul_mem _ (MulOpposite.op _) (move_mem_sections_of_mem _ (sec q φ j i)))
    (eventually_threefoldUltrafilter.2 (.of_forall fun n => eventually_pair_iff_eventually_eventually.2 (.of_forall fun k => (T.shifts.folner ((s n).image (S.exp n)) p).mono fun j h =>
      wideRank_slide L h one (T.shifts.nonempty j) _ (fun φ : s n => mem_image_of_mem _ φ.2) plain (sec (n, k, j)))))
  simp only [left, right] at first second
  grw [sum_le_card_nsmul _ _ ε fun i _ => sub_le_iff_le_add'.2 ((onto i δ (small i)).2 _ (wide (h · |>.1)) (by simp [isUnit_iff_rank.1 unit, (η0 i).le])), e] at first
  exact (mul_le_mul_of_nonneg_left (by simpa [add_comm] using first) (sub_nonneg.2 one)).trans (mid.trans second)

end FormsAsCovers.Summit.Transport
