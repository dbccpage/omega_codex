import Gln.GaussianModel.Varieties.Jets.Main

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GaussianVarieties.Jets
open RamanujanBound RamanujanBound.Variety Finset Filter

theorem exists_homotopy {R W J : Type} [CommRing R] [AddCommGroup W] [Module R W] [Fintype J] (G : ℕ → AddSubgroup W) (κ : W →ₗ[R] W) (x : R) (coef : J → W →ₗ[R] R)
    (ρ : J → W) (level : J → ℕ) (κκ : ∀ w, κ (κ w) = 0) (mem : ∀ j, ρ j ∈ G 1) (κG : ∀ w ∈ G 1, κ w ∈ G 1) (pow : ∀ n, ∀ w ∈ G 1, x ^ n • w ∈ G (n + 1))
    (smul : ∀ j n, ∀ w ∈ G 1, ∀ s ∈ G n, coef j w • s ∈ G (n + 1)) (sum : ∀ w ∈ G 1, ∑ j, coef j w • ρ j = x • w)
    (down : ∀ i j, level j ≤ level i → coef i (κ (ρ j)) = 0) (exact : ∀ n, ∀ w ∈ G (n + 1), κ w = 0 → ∃ s ∈ G (n + 1), κ s = w) (n : ℕ) :
    ∃ s h : J → W, ∀ j, s j ∈ G (n + 1) ∧ (level j < n → κ (s j) = x ^ n • ρ j - ∑ i, coef i (κ (ρ j)) • h i) := by
  induction n with
  | zero => exact ⟨0, 0, by simp⟩
  | succ n ih =>
    obtain ⟨s, h, q⟩ := ih
    refine exists_comm.1 ⟨s, (Classical.skolem (p := fun j w => w ∈ G _ ∧ (_ → κ w = x ^ _ • ρ j - _))).1 fun j => ?_⟩
    obtain l | l := le_or_gt (n + 1) (level j)
    · exact ⟨0, zero_mem _, by omega⟩
    refine (exact _ _ (sub_mem (pow _ _ (mem j)) (sum_mem fun i _ => smul i _ _ (κG _ (mem j)) _ (q i).1)) ?_).imp fun _ => .imp_right fun h _ => h
    let Φ : W →ₗ[R] W := x ^ n • .id - ∑ i, (coef i ∘ₗ κ).smulRight (h i)
    have : κ (∑ i, coef i (κ (ρ j)) • s i) = Φ (∑ i, coef i (κ (ρ j)) • ρ i) := by
      simp only [map_sum, map_smul]
      refine sum_congr rfl fun i _ => ?_
      obtain k | k := le_or_gt (level j) (level i)
      exacts [by simp [down i j k], by simp [Φ, (q i).2 (by omega)]]
    rw [map_sub, this, sum _ (κG _ (mem j))]
    simp [Φ, κκ, pow_succ', mul_smul]

variable {k : Type} [CommRing k] {X Y : Variety k} {S : Blocks}

local notation "𝔵" => Map.ring (Variety.fst X X)
local notation "𝔶" => Map.ring (Variety.snd X X)

theorem evalSnd_mem (φ : Y.A →ₗ[k] k) {g r} (h : r ∈ (X.prod Y).deg g) : evalSnd φ r ∈ X.deg g.1 :=
  box_deg_induction h (fun _ m _ _ => by rw [evalSnd_mul]; exact Submodule.smul_mem _ _ m) fun _ _ a b => by rw [map_add]; exact add_mem a b

theorem evalSnd_fst (φ : Y.A →ₗ[k] k) (a r) : evalSnd φ ((X.fst Y).ring a * r) = a * evalSnd φ r := by
  simpa only [map_one, one_mul, LinearMap.mulLeft_one, LinearMap.comp_id] using evalSnd_smul φ a 1 r

theorem sum_evalSnd {β : Type} [Fintype β] {h} (b : Module.Basis β k (X.deg h)) {g r} (m : r ∈ (X.prod X).deg g) :
    ∑ p, 𝔵 (evalSnd (coord b p) r) * 𝔶 (b p) = if g.2 = h then r else 0 := by
  refine box_deg_induction m (fun x _ y m => ?_) fun _ _ a b => by simp only [map_add, add_mul, sum_add_distrib, a, b, ite_add_zero]
  have : ∑ p, coord b p y • (b p).1 = _ := ((Submodule.coe_sum ..).symm.trans (congrArg Subtype.val (b.sum_repr ⟨_, X.O.proj_mem h y⟩))).trans (X.O.proj_eq_ite m _)
  simpa only [evalSnd_mul, map_sum, sum_mul, ring_smul, smul_mul_assoc, mul_comm (𝔵 x), apply_ite 𝔶, map_zero, ite_zero_mul] using congrArg (𝔶 · * 𝔵 x) this

structure Retracts (J : Ideal (X.prod X).A) {β : Type} [Fintype β] {h} (b : Module.Basis β k (X.deg h)) (g : X.G) (x : X.A) (ρ : β → (X.prod X).A) : Prop where
  mem (p) : ρ p ∈ J
  deg (p) : ρ p ∈ (X.prod X).deg (g, h)
  sum : ∀ f ∈ J, ∑ p, 𝔵 (evalSnd (coord b p) f) * (ρ p - 𝔶 (b p) * 𝔵 x) = 0

variable (X) [e : Embedded X S]

theorem swap_mem_thick {t} {f : (X.prod X).A} (h : f ∈ e.thick t) : ((X.snd X).pair (X.fst X)).ring f ∈ e.thick t := by
  refine SetLike.le_def.1 ((Ideal.map_iSup ..).trans_le (iSup_mono fun i => (Ideal.map_pow ..).trans_le (Ideal.pow_right_mono ?_ _))) (Ideal.mem_map_of_mem _ h)
  refine Ideal.map_le_of_le_comap (Ideal.span_le.2 (Set.range_subset_iff.2 fun j => Ideal.mem_comap.2 (Set.mem_of_eq_of_mem ?_ (minor_mem_diag e i j.2 j.1))))
  simp only [Embedded.minor, map_sub, map_mul, pair_fst, pair_snd, mul_comm]

theorem exists_retracts [Base X] : ∀ᶠ a : ℕ in atTop, ∀ B : ℕ, ∃ c ≥ a, ∀ z : Size S, ∀ w ∈ Set.Icc (a • z.u) (B • z.u), ∀ (β : Idx) (b : Module.Basis β k (X.deg (e.unit w))) j,
    ∃ ρ, Retracts (e.thick z.t) b (c • e.unit z.u) ((e.axes z.u).val j ^ c) ρ := by
  obtain ⟨c₀, C, frame⟩ := exists_frame X
  filter_upwards [eventually_size c₀] with a le B
  refine ⟨(C * B + a) * 2, by omega, fun z w l β b j => ?_⟩
  obtain ⟨f⟩ := frame z.t w ((C * B + a) • z.u) ((le z).trans l.1) (by rw [add_smul, mul_smul]; exact le_add_right (nsmul_le_nsmul_right l.2 C)) (S.axis j)
  rw [e.unit_times, mon_smul, ← axes_val, ← pow_mul] at f
  let σ := (X.snd X).pair (X.fst X)
  refine ⟨fun p => 𝔶 (b p) * 𝔵 ((e.axes z.u).val j ^ ((C * B + a) * 2)) - ∑ r, 𝔵 ((f.D r).hom (𝔵 (b p))) * σ.ring (f.v r), fun p => ?_,
    fun p => sub_mem (box_mem (X.pow_mem ((e.axes z.u).mem j) _) (b p).2) (sum_mem fun r _ => (X.prod X).mul_mem ((X.fst X).map_mem (f.D_mem r _)) (σ.map_mem (f.v_mem r)) ?_),
    fun y m => ?_⟩
  · simpa only [map_sub, map_sum, map_mul, pair_fst, pair_snd, mul_comm (𝔶 (b p))] using swap_mem_thick X (f.sum _ (b p).2)
  · exact Prod.ext (show (C * B + a) • e.unit z.u + (0 + (C * B + a) • e.unit z.u) = _ • _ by module) ((zero_add _).trans (add_zero _))
  have : ∑ p, 𝔵 (evalSnd (coord b p) y) * 𝔶 (b p) ∈ e.thick z.t := by
    rw [← (X.prod X).O.sum_proj y]
    simp only [map_sum, sum_mul]
    rw [sum_comm]
    exact sum_mem fun g _ => by rw [sum_evalSnd b ((X.prod X).O.proj_mem g y)]; split; exacts [(X.prod X).O.proj_mem_of_mem m g, zero_mem _]
  simp only [sub_sub_cancel_left, mul_neg, sum_neg_distrib, neg_eq_zero, mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun r _ => ?_
  replace := f.kills r _ (swap_mem_thick X this)
  simp only [map_sum, map_mul, pair_fst, pair_snd, FirstVariableOperator.map_mul] at this
  simp only [← mul_assoc, ← sum_mul, ← map_mul, ← map_sum, this, map_zero, zero_mul]

variable {X}

set_option maxHeartbeats 800000 in
omit e in
theorem exists_column_homotopy {σ : Type} [Fintype σ] [LinearOrder σ] {J : Ideal (X.prod X).A} [(X.prod X).Homog J] (y : X.System σ) {g x} {h : ℕ → X.G}
    (step : ∀ p, h p = h 0 + p • y.deg) (hx : x ∈ X.deg g) (good : ∀ n p : ℕ, ((X.prod X).O.sub J).Good ((n + 1) • g, h p)) {β : Finset σ → Idx}
    (b : ∀ T, Module.Basis (β T) k (X.deg (h #T))) (ρ : ∀ T, β T → (X.prod X).A) (R : ∀ T, Retracts J (b T) g x (ρ T)) :
    ∃ s t : (Σ T, β T) → Finset σ → (X.prod X).A, ∀ j, (∀ T, s j T ∈ J ∧ s j T ∈ (X.prod X).deg ((Fintype.card σ + 2) • g, h #T)) ∧
      Koszul.d (fun i => 𝔶 (y.val i)) (s j) = 𝔵 (x ^ (Fintype.card σ + 1)) • Pi.single j.1 (ρ _ j.2) -
        ∑ i : Σ T, β T, 𝔵 (evalSnd (coord (b _) i.2) (Koszul.d (fun i => 𝔶 (y.val i)) (Pi.single j.1 (ρ _ j.2)) i.1)) • t i := by
  let W := Finset σ → (X.prod X).A
  let d : W →ₗ[(X.prod X).A] W := Koszul.d fun i => 𝔶 (y.val i)
  let G (n : ℕ) : AddSubgroup W := .pi .univ fun T => J.toAddSubgroup ⊓ ((X.prod X).deg (n • g, h #T)).toAddSubgroup
  have D (g) {T : Finset σ} {j} (m : j ∈ T) : (X.snd X).deg y.deg + (g, h #(T.erase j)) = (g, h #T) :=
    Prod.ext (zero_add g) (show y.deg + h _ = h _ by rw [step, step #T, ← card_erase_add_one m]; module)
  let := Module.compHom W 𝔵
  obtain ⟨s, t, q⟩ := exists_homotopy (R := X.A) G ⟨d.toAddHom, fun a => d.map_smul (𝔵 a)⟩ x
    (fun i : Σ T, β T => ⟨⟨fun w => evalSnd (coord (b _) i.2) (w i.1), fun _ _ => map_add ..⟩, fun a w => evalSnd_fst _ a (w i.1)⟩)
    (fun j => Pi.single j.1 (ρ _ j.2)) (fun j => Fintype.card σ - #j.1) (Koszul.d_d _) (fun j T _ => by
      obtain rfl | n := eq_or_ne T j.1
      exacts [by rw [Pi.single_eq_same]; exact ⟨(R _).mem _, (one_smul ℕ g).symm ▸ (R _).deg _⟩, by rw [Pi.single_eq_of_ne n]; exact AddSubgroup.zero_mem _])
    (fun w m T _ => AddSubgroup.sum_mem _ fun j k => AddSubgroup.zsmul_mem _
      (by exact ⟨J.mul_mem_left _ (m _ trivial).1, (X.prod X).mul_mem ((X.snd X).map_mem (y.mem j)) (m _ trivial).2 (D _ k)⟩) _)
    (fun n w m T t => ⟨J.mul_mem_left _ (m T t).1, (X.prod X).mul_mem ((X.fst X).map_mem (X.pow_mem hx n)) (m T t).2 (Prod.ext (add_smul ..).symm (zero_add _))⟩)
    (fun j n w k s m T t => ⟨J.mul_mem_left _ (m T t).1, (X.prod X).mul_mem ((X.fst X).map_mem (evalSnd_mem _ (k j.1 trivial).2)) (m T t).2
      (Prod.ext (show 1 • g + n • g = _ • _ by module) (zero_add _))⟩)
    (fun w m => funext fun T => by
      have := (R T).sum _ (m T trivial).1
      simp only [mul_sub, sum_sub_distrib, ← mul_assoc, ← sum_mul, sum_evalSnd (b T) (m T trivial).2, ite_true, sub_eq_zero] at this
      refine (Finset.sum_apply ..).trans ((Fintype.sum_sigma _).trans ((Fintype.sum_eq_single T fun U n => sum_eq_zero fun p _ =>
        mul_eq_zero_of_right _ (Pi.single_eq_of_ne (M := fun _ => (X.prod X).A) n.symm _)).trans (.trans ?_ (this.trans (mul_comm ..)))))
      exact sum_congr rfl fun p _ => congrArg (_ * ·) (Pi.single_eq_same (M := fun _ => (X.prod X).A) ..))
    (fun i j l => (congrArg (evalSnd _) (show d _ i.1 = 0 from sum_eq_zero fun r m => by
      rw [Pi.single_eq_of_ne fun q => by have := card_erase_add_one m; have := card_le_univ i.1; simp only [q] at *; omega, smul_zero, smul_zero])).trans (map_zero _))
    (fun n w m z => by
      let M : (X.prod X).Mod := .pi fun T : Finset σ => ((X.prod X).O.sub J).twist (0, h #T)
      have sum (T : Finset σ) : ((n + 1) • g, h #T) = ((n + 1) • g, h 0) + ∑ j ∈ T, ((X.snd X).form (y.form j)).deg := by
        rw [step, show ∑ j ∈ T, ((X.snd X).form (y.form j)).deg = _ from sum_const ((X.snd X).deg y.deg), ← map_nsmul]
        exact Prod.ext (add_zero _).symm rfl
      have this (p) : (fun T => if #T = p then w T else 0) ∈ (Submodule.pi .univ fun _ => J).map d := by
        obtain ⟨s, q⟩ := Mod.koszulExact_of_good (M := (X.prod X).O.sub J) (s := fun j => (X.snd X).form (y.form j)) (p := p) (g := ((n + 1) • g, h 0))
          ((X.snd X).irr_le.trans <| Ideal.radical_le_radical_iff.2 <| (Ideal.map_mono y.irr_le).trans <| (Ideal.map_radical_le _).trans_eq <| by
            rw [Ideal.map_span, ← Set.range_comp]; rfl) (fun T _ => sum T ▸ good n _) (fun T => if #T = p then ⟨w T, (m T trivial).1⟩ else 0)
          ⟨fun T => by split; exacts [(X.prod X).O.mem_of_eq (m T trivial).2 (sum T), zero_mem _], fun T n => ite_eq_right n⟩ <| funext fun T => Subtype.ext <| by
            rw [Koszul.d_apply, Submodule.coe_sum]
            by_cases k : #T = p + 1
            · exact .trans (sum_congr rfl fun j m => by rw [ite_eq_left (by simp [m, k])]; rfl) (congrFun z T)
            · exact sum_eq_zero fun j m => by rw [ite_eq_right (by have := card_erase_add_one m; omega), smul_zero, smul_zero]; rfl
        exact ⟨J.subtype ∘ s, fun T _ => (s T).2, (Koszul.d_comp _ J.subtype s).trans (funext fun T => congr(($q T).1).trans (apply_ite ..))⟩
      obtain ⟨s, mem, q⟩ := Submodule.sum_mem _ (t := range (Fintype.card σ + 1)) fun p _ => this p
      refine ⟨fun T => (X.prod X).O.proj ((n + 1) • g, h #T) (s T), fun T t => ⟨(X.prod X).O.proj_mem_of_mem (mem T t) _, (X.prod X).O.proj_mem _ _⟩, funext fun T => ?_⟩
      rw [← (X.prod X).O.proj_of_mem (m T trivial).2, ← (congrFun q T).trans (show _ = w T by simp [card_le_univ T])]
      refine .trans (sum_congr rfl fun j k => ?_) (map_sum ..).symm
      rw [map_zsmul, ← D _ k, (X.prod X).O.proj_add_smul ((X.snd X).map_mem (y.mem j))]) (Fintype.card σ + 1)
  exact ⟨s, t, fun j => ⟨fun T => (q j).1 T trivial, (q j).2 (by omega)⟩⟩

end GaussianVarieties.Jets
