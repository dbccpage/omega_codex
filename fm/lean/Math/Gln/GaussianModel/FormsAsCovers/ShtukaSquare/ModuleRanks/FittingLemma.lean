import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.SylvesterRanks

noncomputable section
namespace FormsAsCovers.Blur.ModuleRanks
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Submodule Filter Topology
open scoped ENNReal NNReal
variable {𝔻 𝔼 R R' Λ ι : Type} [AddCommGroup 𝔻] [AddCommGroup 𝔼] [Ring R] [Ring R'] [Ring Λ] {𝓡 𝓡' : Graded 𝔻 R} {𝓢 : Graded 𝔼 R'} {ρ : SubquotientModule₂ 𝔻 R Λ → ℝ≥0∞}
  {N N' : SubquotientModule₂ 𝔻 R Λ} {A B : 𝔻 → Submodule Λ N.V} {G : Gauge Λ} {f : 𝔻 → N.V →ₗ[Λ] N'.V} {𝓓 : Finset 𝔻}

theorem IsRank.fitting (r : IsRank 𝓡 ρ) (h : N.IsHom N' 𝓡 f) (a : N.Stable 𝓡 A) (l : A ≤ N.top) :
    ρ N' + ρ (N.quot A) ≤ ρ N + ρ (N'.quot ((N.sub A).range N' f)) := by
  have k : N.IsHom (N'.prod (N.quot A)) 𝓡 fun t => (f t).prod .id := ⟨h.src, h.tgt.prod (h.src.quot a),
    fun x => by rw [prod_sup_prod]; exact ⟨h.top x, mem_sup_left x⟩, fun x y => ⟨h.bot x y, mem_sup_left y⟩, fun m x => ⟨h.comm m x, by simp⟩⟩
  have st := SubquotientModule₂.IsHom.stable (N := N.sub A) (N' := N') (f := f) ⟨h.src.sub a, h.tgt, fun x => h.top (l _ x), fun x => h.bot (l _ x), fun m x => h.comm m (l _ x)⟩
  refine (r.sum h.tgt (h.src.quot a)).trans ((r.le_hom k).trans (add_le_add le_rfl (r.onto (f := fun _ => .inl Λ N'.V N.V)
    ⟨h.tgt.quot st, k.tgt.quot k.stable, fun x => mem_sup_left ⟨x, zero_mem _⟩, fun {t _} _ y => ?_, by simp⟩ fun t η x => ?_)))
  · obtain ⟨_, ⟨ξ, x, rfl⟩, β, z, rfl⟩ := Submodule.mem_sup.1 ((show N'.bot t ⊔ _ ≤ (A t).map (f t) ⊔ N'.bot t from _root_.sup_le le_sup_right le_rfl) y)
    exact mem_sup.2 ⟨(β, -ξ), ⟨z, mem_sup_right (neg_mem x)⟩, _, mem_sup_left ⟨ξ, l t x, rfl⟩, by simp [add_comm]⟩
  replace x := k.tgt.part_le x
  obtain ⟨u, y, β, z, e⟩ := mem_sup.1 (h.top x.2)
  exact mem_sup.2 ⟨_, ⟨η.1 - u, sub_mem x.1 y, rfl⟩, _, add_mem_sup (show (-β, (0 : N.V)) ∈ _ from ⟨neg_mem z, zero_mem _⟩) (mem_sup_left ⟨η.2, x.2, rfl⟩), by simp [← e]⟩

theorem SubquotientModule₂.IsHom.len_eq (h : N.IsHom N' 𝓡 f) (o : N.Onto N' f) (t) : N'.len G t = G (N.part t) ((N'.bot t).comap (f t)) := by
  have m := 𝓡.one_mem' t
  rw [← G.map_left, SubquotientModule₂.len, ← G.sup_self, ← G.sup_self (map _ (N.part t))]
  refine congrArg (G · _) (le_antisymm (sup_le ?_ le_sup_right) (sup_le ?_ le_sup_right))
  · exact fun η y => h.tgt.eq_of_part y ▸ h.act_mem m (o t y)
  rintro _ ⟨_, ⟨ξ, x, rfl⟩, rfl⟩
  obtain ⟨u, y, β, z, e⟩ := mem_sup.1 (h.top x)
  exact mem_sup.2 ⟨_, ⟨u, y, rfl⟩, _, add_mem (h.comm m x) (h.tgt.bot m _ z), by rw [← e, map_add]; abel⟩

theorem isRank_len (t : 𝔻) : IsRank 𝓡 fun N : SubquotientModule₂ 𝔻 R Λ => N.len G t where
  onto h o := by rw [h.len_eq o, SubquotientModule₂.len, ← G.self_inf _ (SubquotientModule₂.bot _ t)]; exact G.anti_right fun _ x => h.bot (h.src.part_le x.1) x.2
  iso h o i := by rw [h.len_eq o, ← G.self_inf]; exact G.anti_right fun _ x => i _ _ x.1 x.2
  ext h a l := (h.len_add a l t).ge
  sum _ _ := SubquotientModule₂.len_prod.ge

structure IsFirm (𝓡 : Graded 𝔻 R) (G : Gauge Λ) (ρ : SubquotientModule₂ 𝔻 R Λ → ℝ≥0∞) : Prop extends IsRank 𝓡 ρ where
  null {N : SubquotientModule₂ 𝔻 R Λ} {A B : 𝔻 → Submodule Λ N.V} : N.Over 𝓡 → (N.mod A B).Over 𝓡 → A ≤ N.top → B ≤ N.bot → (∀ t, G (N.top t) (A t ⊔ B t) = 0) →
    (∀ t, G (N.bot t) (B t) = 0) → ρ (N.mod A B) ≤ ρ N

theorem IsLipschitz.isFirm (r : IsLipschitz 𝓡 G 𝓓 ρ) : IsFirm 𝓡 G ρ := ⟨r.1, fun {N A B} h k a b x y => by
  have o := h.mod (B := B) h.top k.bot
  have e : (N.mod N.top (B ⊔ A)).mass G 𝓓 = 0 := Finset.sum_eq_zero fun t _ => bot_unique ((G.mono h.part_le (sup_comm ..).le).trans (x t).le)
  have e' : (N.mod N.bot B).mass G 𝓓 = 0 := Finset.sum_eq_zero fun t _ => bot_unique ((G.mono_left (h.sub h.bot).part_le).trans (y t).le)
  have st := h.top.inf h.bot
  have one := r.sub (N := N.mod N.top B) (A := A) o k.top a
  have two := r.ext (N := N.mod N.top B) (A := N.top ⊓ N.bot) o st inf_le_left
  have three : ρ (N.mod (N.top ⊓ N.bot) B) ≤ 0 :=
    (r.le (h.mod (B := B) st k.bot)).trans ((Finset.sum_le_sum fun _ _ => SubquotientModule₂.len_sub_le (N := N.mod N.bot B) inf_le_right).trans e'.le)
  have four := r.mod_le h h.top (SubquotientModule₂.Stable.sup (N := N) (A := B) k.bot st) le_sup_left le_sup_left le_sup_right
  simpa using one.trans (add_le_add (two.trans (add_le_add three four)) e.le)⟩

theorem isLipschitz_len (t : 𝔻) : IsLipschitz 𝓡 G {t} fun N : SubquotientModule₂ 𝔻 R Λ => N.len G t :=
  ⟨isRank_len t, by simp [SubquotientModule₂.mass], fun _ _ l => (SubquotientModule₂.len_sub_le l).trans le_self_add⟩

namespace IsFirm
variable (r : IsFirm 𝓡 G ρ)
include r

theorem mono (l : 𝓡 ≤ 𝓡') : IsFirm 𝓡' G ρ := ⟨r.1.mono l, fun h k => r.null (h.mono l) (k.mono l)⟩

theorem const_mul (c : ℝ≥0∞) : IsFirm 𝓡 G (c * ρ ·) := ⟨r.1.const_mul c, fun h k a b x y => by grw [r.null h k a b x y]⟩

theorem pull {p Φ} (m : 𝓡.Maps 𝓢 p Φ) : IsFirm 𝓢 G fun N : SubquotientModule₂ 𝔼 R' Λ => ρ (N.pull p Φ) :=
  ⟨r.1.pull m, fun h k a b x y => r.null (h.pull m) (k.pull m) (fun _ => a _) (fun _ => b _) (fun _ => x _) fun _ => y _⟩

theorem cut {𝔞} (i : 𝓡.IsIdeal 𝔞) : IsFirm 𝓡 G fun N => ρ (N.cut 𝔞) := by
  refine ⟨r.1.cut i, fun {N A B} h k a b x y => r.null (N := N.cut 𝔞) (h.cut i) (k.cut i) a (sup_le_sup b fun _ => SubquotientModule₂.ideal_mono (N := N) le_rfl a)
    (fun t => bot_unique ((G.anti_right (sup_le_sup_left le_sup_left _)).trans (x t).le)) fun t => bot_unique ((G.sup_le_add ..).trans (add_nonpos
      ((G.anti_right le_sup_left).trans (y t).le) (G.iSup_eq_zero.2 fun p => G.iSup_eq_zero.2 fun m => bot_unique ?_).le))⟩
  refine (G.anti_right ?_).trans ((G.map_le ..).trans (x _).le)
  exact map_le_iff_le_comap.2 (_root_.sup_le (fun _ z => mem_sup_right (SubquotientModule₂.mem_ideal (N := N) m rfl z)) fun _ z => mem_sup_left (k.bot (Graded.mem_sub (i.subset m) t) _ z))

end IsFirm

theorem isFirm_sum (Z : Finset ι) {ρ : ι → SubquotientModule₂ 𝔻 R Λ → ℝ≥0∞} (h : ∀ i, IsFirm 𝓡 G (ρ i)) : IsFirm 𝓡 G fun N => ∑ i ∈ Z, ρ i N :=
  ⟨isRank_sum Z fun i => (h i).1, fun o k a b x y => Finset.sum_le_sum fun i _ => (h i).null o k a b x y⟩

theorem isFirm_lim {l : Filter ι} [l.NeBot] {σ : ι → SubquotientModule₂ 𝔻 R Λ → ℝ≥0∞} (h : ∀ i, IsFirm 𝓡 G (σ i)) (lim : ∀ N, Tendsto (σ · N) l (𝓝 (ρ N))) : IsFirm 𝓡 G ρ :=
  ⟨isRank_lim (fun i => (h i).1) lim, fun o k a b x y => le_of_tendsto_of_tendsto' (lim _) (lim _) fun i => (h i).null o k a b x y⟩

abbrev SubquotientModule₂.quots (N : SubquotientModule₂ 𝔻 R Λ) (J : ι → 𝔻 → Submodule Λ N.V) : SubquotientModule₂ 𝔻 R Λ :=
  ⟨ι → N.V, fun a b s => (N.act a b s).compLeft ι, fun t => .pi .univ fun _ => N.top t, fun t => .pi .univ fun i => N.bot t ⊔ J i t⟩

variable {J : ι → 𝔻 → Submodule Λ N.V}

theorem SubquotientModule₂.Over.quots (h : N.Over 𝓡) (j : ∀ i, N.Stable 𝓡 (J i)) : (N.quots J).Over 𝓡 :=
  ⟨⟨fun x y => by simp only [h.add x y]; rfl, fun x y => by simp only [h.mul x y]; rfl⟩, fun _ _ _ m _ x i z => h.top m _ (x i z),
    fun _ _ _ m _ x i z => h.bot.sup (j i) m _ (x i z)⟩

theorem IsRank.prod (r : IsRank 𝓡 ρ) (h : N.Over 𝓡) (k : N'.Over 𝓡) : ρ (N.prod N') = ρ N + ρ N' := by
  have a : (N.prod N').Stable 𝓡 fun t => (N.top t).prod ⊥ := (h.prod (k.sub SubquotientModule₂.stable_bot)).top
  refine le_antisymm ((r.ext (h.prod k) a fun _ => prod_mono le_rfl bot_le).trans (add_le_add ?_ ?_)) (r.sum h k)
  · exact r.onto (f := fun _ => .inl Λ N.V N'.V) ⟨h, (h.prod k).sub a, fun x => mem_sup_left ⟨x, rfl⟩, fun _ y => ⟨y, zero_mem _⟩, by simp⟩
      fun t => ((h.prod k).sub a).part_le.trans (le_sup_of_le_left (map_inl _).ge)
  refine r.onto (f := fun _ => .inr Λ N.V N'.V) ⟨k, (h.prod k).quot a, fun x => mem_sup_left ⟨zero_mem _, x⟩, fun _ y => mem_sup_left ⟨zero_mem _, y⟩, by simp⟩ fun t ξ x => ?_
  replace x := (h.prod k).part_le x
  exact mem_sup.2 ⟨_, ⟨ξ.2, x.2, rfl⟩, (ξ.1, 0), mem_sup_right ⟨x.1, rfl⟩, by simp⟩

theorem IsRank.quots (r : IsRank 𝓡 ρ) (h : N.Over 𝓡) {k} (z : k ≠ 0) {J : Fin k → 𝔻 → Submodule Λ N.V} (j : ∀ i, N.Stable 𝓡 (J i)) :
    ρ (N.quots J) = ∑ i, ρ (N.quot (J i)) := by
  have iso {N N' : SubquotientModule₂ 𝔻 R Λ} (f) (h : N.IsHom N' 𝓡 f) (o i) := (r.iso h o i).antisymm (r.onto h o)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero z
  clear z
  induction k with
  | zero =>
    rw [Fin.sum_univ_one]
    exact iso (N := N.quots J) (fun _ => .proj 0) ⟨h.quots j, h.quot (j 0), fun x => mem_sup_left (x 0 trivial), fun _ y => y 0 trivial, by simp⟩
      (fun t ξ x => mem_sup_left ⟨fun _ => ξ, fun _ _ => h.part_le x, rfl⟩) fun _ _ _ y => Fin.forall_fin_one.2 fun _ => y
  | succ k e =>
    rw [Fin.sum_univ_succ, ← e fun _ => j _, ← r.prod (h.quot (j 0)) (h.quots fun _ => j _)]
    exact iso (N := N.quots J) (fun _ => (LinearMap.proj 0).prod (.funLeft Λ N.V Fin.succ)) ⟨h.quots j, (h.quot (j 0)).prod (h.quots fun _ => j _),
      fun x => mem_sup_left ⟨x 0 trivial, fun _ => x _⟩, fun _ y => ⟨y 0 trivial, fun _ => y _⟩, fun _ _ => Set.mem_of_eq_of_mem (sub_self _) (Submodule.zero_mem _)⟩
      (fun t ξ x => have x := ((h.quot (j 0)).prod (h.quots fun i : Fin (k + 1) => j i.succ)).part_le x
        mem_sup_left ⟨Fin.cons ξ.1 ξ.2, Fin.forall_fin_succ.2 ⟨fun _ => x.1, x.2⟩, rfl⟩) fun _ _ _ y => Fin.forall_fin_succ.2 ⟨fun _ => y.1, y.2⟩

theorem SubquotientModule₂.cut_quots [Finite ι] (𝔞) : (N.quots J).cut 𝔞 = (N.cut 𝔞).quots J := by
  classical
  have e (t) : (N.quots J).ideal 𝔞 (N.quots J).top t = .pi .univ fun _ => N.ideal 𝔞 N.top t := by
    have this (x : Module.End Λ N.V) (i : ι) : x.compLeft ι ∘ₗ .single Λ (fun _ => N.V) i = .single Λ (fun _ => N.V) i ∘ₗ x :=
      LinearMap.ext fun ξ => funext (Pi.apply_single (fun _ => x) (by simp) i ξ)
    simp only [ideal, ← iSup_map_single, Submodule.map_iSup, ← map_comp, this, iSup_subtype']; exact iSup_comm
  refine congrArg (SubquotientModule₂.mk _ _ _) (funext fun t => (congrArg ((N.quots J).bot t ⊔ ·) (e t)).trans ?_)
  simp only [← iSup_map_single, Pi.sup_apply, Submodule.map_sup, iSup_sup_eq]; exact sup_right_comm ..

end FormsAsCovers.Blur.ModuleRanks
