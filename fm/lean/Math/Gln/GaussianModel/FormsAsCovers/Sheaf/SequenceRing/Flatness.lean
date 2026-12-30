import Gln.GaussianModel.FormsAsCovers.Sheaf.SequenceRing.RanksVolumes

noncomputable section

namespace FormsAsCovers.Sheaf.Ring

open GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Function Filter Topology
open Grand.Toric (points)
open scoped ENNReal

variable {K E ι β : Type} [OpField K] [AddCommGroup E] [Module ℚ E] {d : ℕ} (X : Variety K E d) {D W : Val E → ℝ} {r : ℝ}
  {Y Z : Submodule (Values K)ᵐᵒᵖ X.Amb} {𝒴 𝒵 : Submodule (UltraPower K late)ᵐᵒᵖ X.Lim}

def Absorbs (W : Val E → ℝ) : Prop := ∃ t > (0 : ℝ), t • X.H ≤ W

variable {X} in
theorem Absorbs.nonneg : Absorbs X W → 0 ≤ W := fun ⟨_, p, l⟩ G => (mul_nonneg p.le (X.H_nonneg G)).trans (l G)

variable {X} in
theorem Absorbs.mono (l : D ≤ W) : Absorbs X D → Absorbs X W := fun ⟨t, p, h⟩ => ⟨t, p, h.trans l⟩

variable {X} in
theorem Absorbs.smul (q : 0 < r) : Absorbs X W → Absorbs X (r • W) := fun ⟨t, p, l⟩ => ⟨r * t, mul_pos q p, by rw [mul_smul]; gcongr⟩

variable {X} in
theorem Absorbs.vol_pos : Absorbs X W → 0 < X.vol W := fun ⟨t, p, l⟩ => by
  obtain ⟨q, a, b⟩ := exists_rat_btwn p
  grw [← vol_mono X (D := (q : ℝ) • X.H) (le_trans (fun G => mul_le_mul_of_nonneg_right b.le (X.H_nonneg G)) l), vol_smul X X.polytope (mod_cast a.le)]
  exact mul_pos (pow_pos a _) X.vol_pos

theorem exists_le_H (p : IsPolytope D) : ∃ k : ℕ, D ≤ (k : ℝ) • X.H := by
  obtain ⟨s, -, h⟩ := isPolytope_iff.1 p
  choose c _ l using X.absorbs
  obtain ⟨k, m⟩ := (s.eventually_all.2 fun φ _ => tendsto_natCast_atTop_atTop.eventually_ge_atTop (c φ)).exists
  exact ⟨k, fun G => let ⟨φ, i, e⟩ := h G; e ▸ (l φ G).trans (mul_le_mul_of_nonneg_right (m φ i) (X.H_nonneg G))⟩

def gen (W : Val E → ℝ) (𝒵 : Submodule (UltraPower K late)ᵐᵒᵖ X.Lim) : Submodule (Values K)ᵐᵒᵖ X.Amb := ⨆ b ∈ 𝒵, (X.Γ W).map (X.act b)

variable {X}

theorem gen_le : gen X W 𝒵 ≤ Y ↔ ∀ b ∈ 𝒵, ∀ ξ ∈ X.Γ W, b • ξ ∈ Y := iSup₂_le_iff.trans (forall₂_congr fun _ _ => Submodule.map_le_iff_le_comap)
theorem mem_gen {b ξ} (m : b ∈ 𝒵) (h : ξ ∈ X.Γ W) : b • ξ ∈ gen X W 𝒵 := gen_le.1 le_rfl b m ξ h
theorem gen_mono : Monotone (gen X W) := fun _ _ l => gen_le.2 fun _ m _ => mem_gen (l m)
theorem gen_le_Γ (l : 𝒵 ≤ secs X D) : gen X W 𝒵 ≤ X.Γ (D + W) := gen_le.2 fun _ m => l m W

theorem gen_sup : gen X W (𝒴 ⊔ 𝒵) ≤ gen X W 𝒴 ⊔ gen X W 𝒵 := gen_le.2 fun _ m ξ h => by
  obtain ⟨a, i, b, j, rfl⟩ := Submodule.mem_sup.1 m
  exact add_smul a b ξ ▸ Submodule.add_mem_sup (mem_gen i h) (mem_gen j h)

theorem gen_map (s : X.Lim) : gen X W (𝒵.map (act _ _ s)) ≤ (gen X W 𝒵).map (X.act s) := gen_le.2 <| by
  rintro _ ⟨b, m, rfl⟩ ξ h; exact ⟨_, mem_gen m h, (mul_smul ..).symm⟩

variable (X D Z 𝒵) in
structure Under : Prop where
  pair : IsPair X.Lim X.Γ (secs X) Z 𝒵
  left : Z ≤ X.Γ D
  right : 𝒵 ≤ secs X D

theorem Under.mono (h : Under X D Z 𝒵) (l : D ≤ W) : Under X W Z 𝒵 := ⟨h.1, h.2.trans (X.Γ_mono l), fun _ m => X.𝒜_mono l (h.3 m)⟩

theorem Under.map (h : Under X D Z 𝒵) {s} (m : s ∈ X.𝒜 W) : Under X (W + D) (Z.map (X.act s)) (𝒵.map (act _ _ s)) :=
  ⟨h.1.map s, (Submodule.map_mono h.2).trans (map_act_le X m D), Submodule.map_le_iff_le_comap.2 fun _ k => X.mul_mem m (h.3 k)⟩

theorem Under.proj [Fintype ι] [Finite β] (D : ι → Val E → ℝ) (g : β → ι → X.Lim) (j) :
    Under X (D j) ((sols X.Γ D g).map (.proj j)) ((sols (secs X) D g).map (.proj j)) :=
  ⟨.proj D g j, Submodule.map_le_iff_le_comap.2 fun _ m => (mem_sols.1 m).1 j, Submodule.map_le_iff_le_comap.2 fun _ m => (mem_sols.1 m).1 j⟩

theorem exists_dvd {a b} (i : a ∈ 𝒵) (j : b ∈ 𝒵) : ∃ c ∈ 𝒵, c ∣ a ∧ c ∣ b :=
  (exists_sample (UltraPower K late) (Set.toFinite {a, b})).imp fun _ h => ⟨Submodule.span_le.2 (Set.pair_subset i j) h.1, by simpa using h.2⟩

theorem Under.le_gen_of {k : ℕ} (h : Under X ((k : ℝ) • X.H) Z 𝒵) (w : Absorbs X W) (n : ℕ) :
    (n / (n + (k + 1)) : ℝ) ^ d * (Rk Z ⊥).toReal ≤ (Rk (gen X W 𝒵) ⊥).toReal := by
  set c := (n / (n + (k + 1)) : ℝ) ^ d
  let f (Z : Submodule (Values K)ᵐᵒᵖ X.Amb) 𝒵 : ℝ := (Rk (gen X W 𝒵) ⊥).toReal - c * (Rk Z ⊥).toReal
  have fin {D Z 𝒵} (h : Under X D Z 𝒵) := And.intro (Rk_ne_top X h.2 ⊥) (Rk_ne_top X (gen_le_Γ (W := W) h.3) ⊥)
  obtain ⟨t, t0, w⟩ := w
  obtain ⟨M, sub, cover⟩ := exists_units X (X.polytope.natCast_smul n) .zero t0
  let S := {x | ∃ ψ Y 𝒴, Under X (Toric.lin ψ + (k : ℝ) • X.H) Y 𝒴 ∧ f Y 𝒴 = x}
  have move {D Y 𝒴} (u : Under X D Y 𝒴) ψ : f (Y.map (X.act (X.unit ψ))) (𝒴.map (act _ _ (X.unit ψ))) ≤ f Y 𝒴 := by
    simp only [f, gauge_map_eq _ (injective_act X (X.unit.val_isUnit ψ)), sub_le_sub_iff_right]
    exact ENNReal.toReal_mono (fin u).2 ((Rk.mono_left (gen_map _)).trans (gauge_map_le ..))
  have centre {x} : x ∈ S → ∃ Y 𝒴, Under X ((k : ℝ) • X.H) Y 𝒴 ∧ f Y 𝒴 ≤ x := fun ⟨ψ, Y, 𝒴, u, e⟩ =>
    ⟨_, _, (u.map (X.unit_mem (φ := -ψ) fun _ => le_rfl)).mono fun _ => by simp, e ▸ move u _⟩
  have mem : f Z 𝒵 ∈ S := ⟨0, Z, 𝒵, by simpa, rfl⟩
  have bdd : BddBelow S := ⟨0 - c * X.vol ((k : ℝ) • X.H), fun x m => let ⟨Y, 𝒴, u, l⟩ := centre m
    le_trans (sub_le_sub ENNReal.toReal_nonneg (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (Rk_ne_top X le_rfl _) (Rk.mono_left u.2)) (by positivity))) l⟩
  refine sub_nonneg.1 (le_trans (le_of_forall_pos_le_add fun δ p => ?_) (csInf_le bdd mem))
  obtain ⟨ε, q, small⟩ := exists_pos_mul_lt p (M.card + 1)
  obtain ⟨x, m, lt⟩ := exists_lt_of_csInf_lt ⟨_, mem⟩ (lt_add_of_pos_right (sInf S) q)
  obtain ⟨Y, 𝒴, u, le⟩ := centre m
  have key (M : Finset E) (sub : ↑M ⊆ points ((n : ℝ) • X.H)) : ∃ A 𝒜, Under X ((n : ℝ) • X.H + (k : ℝ) • X.H) A 𝒜 ∧
      (∀ ψ ∈ M, 𝒴.map (act _ _ (X.unit ψ)) ≤ 𝒜) ∧ (∀ a ∈ 𝒜, ∃ b ∈ 𝒴, b ∣ a) ∧ f A 𝒜 ≤ sInf S + (M.card + 1) * ε := by
    induction M using Finset.cons_induction with
    | empty => exact ⟨Y, 𝒴, u.mono (le_add_of_nonneg_left (smul_nonneg (by simp) X.H_nonneg)), by simp, fun a m => ⟨a, m, dvd_rfl⟩, by simpa using le.trans lt.le⟩
    | cons ψ M _ ih =>
      rw [Finset.coe_cons, Set.insert_subset_iff] at sub
      obtain ⟨A, 𝒜, a, all, dvd, l⟩ := ih sub.2
      have v := u.map (X.unit_mem (D := Toric.lin ψ) fun _ => le_rfl)
      have v' := v.mono (add_le_add_left sub.1 _)
      have i : Under X _ _ _ := ⟨a.1.inf v.1, inf_le_right.trans v.2, inf_le_right.trans v.3⟩
      have s : Under X _ _ _ := ⟨a.1.sup v.1, sup_le a.2 v'.2, sup_le a.3 v'.3⟩
      refine ⟨_, _, s, (Finset.forall_mem_cons ..).2 ⟨le_sup_right, fun ψ m => (all ψ m).trans le_sup_left⟩, fun _ m => ?_, ?_⟩
      · obtain ⟨a, i, _, ⟨b, j, rfl⟩, rfl⟩ := Submodule.mem_sup.1 m
        obtain ⟨a', i, e⟩ := dvd a i
        obtain ⟨c, m, x, y⟩ := exists_dvd i j
        exact ⟨c, m, dvd_add (x.trans e) (y.trans ⟨_, X.commute_unit ψ b⟩)⟩
      have one := congrArg ENNReal.toReal (Rk.sup_add_inf (X := A) (Y := Y.map (X.act (X.unit ψ))) bot_le)
      have two := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨(fin a).2, (fin v).2⟩)
        ((add_le_add (Rk.mono_left gen_sup) (Rk.mono_left (gen_mono.map_inf_le ..))).trans (Rk.sup_add_inf bot_le).le)
      rw [ENNReal.toReal_add (fin s).1 (fin i).1, ENNReal.toReal_add (fin a).1 (fin v).1] at one
      rw [ENNReal.toReal_add (fin s).2 (fin i).2, ENNReal.toReal_add (fin a).2 (fin v).2] at two
      have three := csInf_le bdd ⟨ψ, _, _, i, rfl⟩
      have four := (move u ψ).trans le
      simp only [f, Finset.card_cons, Nat.cast_succ] at l three four ⊢
      linarith [congrArg (c * ·) one]
  obtain ⟨A, 𝒜, a, all, dvd, l⟩ := key M sub
  suffices 0 ≤ f A 𝒜 by linarith
  have c0 : 0 ≤ c := by positivity
  obtain z | pos := c0.eq_or_lt
  · simp [f, ← z]
  have v := X.vol_pos
  have e : X.vol ((n : ℝ) • X.H) = c * ((n + (k + 1)) ^ d * X.vol X.H) := by rw [vol_nat_smul X X.polytope]; simp only [c, div_pow]; field_simp
  have := Rk_le_of_space X a.1 (t := n + (k + 1)) (by positivity) (a.2.trans (X.Γ_le_space one_pos fun G => by simp; linarith))
    (r := (Rk (gen X W 𝒜) ⊥).toReal / X.vol ((n : ℝ) • X.H)) fun _ m => by
      obtain ⟨b, i, z, rfl⟩ := dvd _ m
      have l : (X.Γ ((n : ℝ) • X.H)).map (X.act b) ≤ gen X W 𝒜 := Submodule.map_le_iff_le_comap.2 <| (add_zero ((n : ℝ) • X.H) ▸ cover).trans <|
        Finset.sup_le fun ψ m => Submodule.map_le_iff_le_comap.2 fun ξ h => by
          simpa [← mul_smul, (X.commute_unit ψ b).eq] using mem_gen (all ψ m ⟨b, i, rfl⟩) (X.Γ_mono (by simpa using w) h)
      have := (X.Rk_Γ ((n : ℝ) • X.H)).ge
      grw [← Rk.map_add_ker (X.act b), Rk_ker_le, l, ← ENNReal.ofReal_toReal (fin a).2] at this
      have p := mul_nonneg (vol_nonneg X ((n : ℝ) • X.H)) (sub_nonneg.2 (GaussianFoundations.Laurent.rank_le_one b))
      rw [← ENNReal.ofReal_add (by simp) p, ENNReal.ofReal_le_ofReal_iff (add_nonneg (by simp) p)] at this
      exact (rank_mul_le_left b z).trans ((le_div_iff₀ (by rw [e]; positivity)).2 (by linarith))
  replace this := ENNReal.toReal_le_of_le_ofReal (mul_nonneg (div_nonneg (by simp) (by simp)) (by simp)) this
  rw [e, vol_smul X X.polytope (by positivity)] at this
  exact sub_nonneg.2 (by grw [this]; push_cast; exact le_of_eq (by field_simp))

theorem Under.le_gen (h : Under X D Z 𝒵) (p : IsPolytope D) (w : Absorbs X W) : Rk Z ⊥ ≤ Rk (gen X W 𝒵) ⊥ := by
  obtain ⟨k, l⟩ := exists_le_H X p
  rw [← ENNReal.toReal_le_toReal (Rk_ne_top X h.2 _) (Rk_ne_top X (gen_le_Γ h.3) _)]
  simpa using le_of_tendsto' (((tendsto_natCast_div_add_atTop (k + 1 : ℝ)).pow d).mul_const _) ((h.mono l).le_gen_of w)

theorem Under.Rk_le (h : Under X D Z 𝒵) (p : IsPolytope D) (small : ∀ b ∈ 𝒵, ‖b‖ ≤ r) : Rk Z ⊥ ≤ .ofReal (X.vol D * r) := by
  refine ge_of_tendsto (ENNReal.tendsto_ofReal ((X.axioms.tendsto_vol D).mul_const r)) (eventually_nhdsWithin_of_forall fun t t0 => ?_)
  refine (h.le_gen p ⟨t, t0, le_rfl⟩).trans ((Rk.mono_left (X' := ⨆ b : 𝒵, X.Γ (D + t • X.H) ⊓ (X.act b).range)
    (gen_le.2 fun b m ξ k => Submodule.mem_iSup_of_mem ⟨b, m⟩ ⟨h.3 m _ ξ k, ξ, rfl⟩)).trans ?_)
  rw [Rk.iSup_left]
  · exact iSup_le fun b => by grw [Rk_range_le, small b b.2]; simp
  · have le {a c : X.Lim} : c ∣ a → (X.act a).range ≤ (X.act c).range := by rintro ⟨z, rfl⟩ _ ⟨ξ, rfl⟩; exact ⟨_, (mul_smul ..).symm⟩
    exact fun a b => let ⟨c, m, x, y⟩ := exists_dvd a.2 b.2; ⟨⟨c, m⟩, inf_le_inf_left _ (le x), inf_le_inf_left _ (le y)⟩

variable (X W) in
def gens (s : Set (ι → X.Lim)) : Submodule (Values K)ᵐᵒᵖ (ι → X.Amb) := ⨆ b ∈ s, (X.Γ W).map (col b)

variable {s s' : Set (ι → X.Lim)}

theorem gens_le {Y} : gens X W s ≤ Y ↔ ∀ b ∈ s, ∀ ξ ∈ X.Γ W, (fun j => b j • ξ) ∈ Y := iSup₂_le_iff.trans (forall₂_congr fun _ _ => Submodule.map_le_iff_le_comap)
theorem mem_gens {b ξ} (m : b ∈ s) (h : ξ ∈ X.Γ W) : (fun j => b j • ξ) ∈ gens X W s := gens_le.1 le_rfl b m ξ h
theorem gens_mono (l : D ≤ W) (k : s ⊆ s') : gens X D s ≤ gens X W s' := gens_le.2 fun _ m _ h => mem_gens (k m) (X.Γ_mono l h)
theorem gens_insert (b) : gens X W (insert b s) = gens X W s ⊔ (X.Γ W).map (col b) := iSup_insert.trans (sup_comm ..)

theorem sols_le_gens [Fintype ι] [Finite β] {D : ι → Val E → ℝ} (p : ∀ j, IsPolytope (D j)) (w : Absorbs X W) (g : β → ι → X.Lim) :
    Rk (sols X.Γ D g) ⊥ ≤ Rk (gens X W (sols (secs X) D g : Set (ι → X.Lim))) ⊥ := by
  classical
  obtain ⟨s, z⟩ : ∃ s : Finset ι, ∀ ξ ∈ sols X.Γ D g, ∀ j ∉ s, ξ j = 0 := ⟨.univ, by simp⟩
  induction s using Finset.induction generalizing β with
  | empty => exact (Rk.eq_zero fun ξ m => funext fun j => z ξ m j (by simp)).trans_le bot_le
  | insert j s _ ih =>
    let g' (k : Option β) : ι → X.Lim := k.elim (Pi.single j 1) g
    have a : sols X.Γ D g' = sols X.Γ D g ⊓ (LinearMap.proj j).ker := by ext; simp [g', Option.forall, Pi.single_apply]; tauto
    have b : sols (secs X) D g' = sols (secs X) D g ⊓ (LinearMap.proj j).ker := by ext; simp [g', Option.forall, Pi.single_apply]; tauto
    have := ih g' fun ξ m i n => if e : i = j then e ▸ (a.le m).2 else z ξ (a.le m).1 i (by simp [e, n])
    rw [← Rk.map_add_ker (.proj j) (gens ..), ← Rk.map_add_ker (.proj j) (sols X.Γ D g), ← a]
    refine add_le_add (((Under.proj D g j).le_gen (p j) w).trans (Rk.mono_left (gen_le.2 ?_))) (this.trans (Rk.mono_left (gens_le.2 fun c m ξ h => ?_)))
    · rintro _ ⟨c, m, rfl⟩ ξ h; exact ⟨_, mem_gens m h, rfl⟩
    · exact ⟨mem_gens (b.le m).1 h, by simp [show c j = 0 from (b.le m).2]⟩

end FormsAsCovers.Sheaf.Ring
