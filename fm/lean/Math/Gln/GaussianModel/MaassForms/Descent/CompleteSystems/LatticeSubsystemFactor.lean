import Gln.GaussianModel.MaassForms.Descent.CompleteSystems.Orders
import Gln.GaussianModel.MaassForms.RichFields.Complement
import Gln.GaussianModel.Foundations.MovingDivisors.RegularDivisors.RankOneReduction

noncomputable section
namespace Maass.Descent.Systems
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Sheaf Places MeasureTheory Filter Topology
open scoped Finset

variable {Ω : Lin} [World Ω] {ι : Type} [Finite ι] {k : SubField Ω} {T : Class Ω}

structure Over (k : SubField Ω) (T : Class Ω) : Prop where
  rich : k.Rich
  neutral : k.toClass ≤ Neutral
  le : k.toClass ≤ T
  bdl : T ≤ Bdl
  old : T ≤ (old k).toClass
  copy {A : Ω.Sub Unit} (g) : T A → T (perm g A)
  minimiser {A : Ω.Sub Unit} {Λ : ℝ} : T A → 0 ≤ Λ → ∃ K, k K ∧ cost A Λ K = hull A Λ

variable [Sheaves Ω] {X Y : Ω.Sub ι} {Φ : Ω.Sub (ι ⊕ Unit)}

theorem sheaf_pack_sup (p : IsPacking Φ) (n : Neutral Φ) (x : Bdl X) (y : Bdl Y) (i : Indep X Φ) (j : Indep Y Φ) :
    sheaf (pack Φ X) ⊔ sheaf (pack Φ Y) = pack (sheaf Φ) (sheaf X ⊔ sheaf Y) := by
  have one {X : Ω.Sub ι} (x : Bdl X) (i : Indep X Φ) : sheaf (pack Φ X) = pack (sheaf Φ) (sheaf X) := by
    have e : sat (pack (sheaf Φ) (sheaf X)) = pack Φ X := by simp [n.1, x]
    rw [← e, sheaf_sat_eq_iff, e, p.height_pack n (apart_sheaf i), p.ht_pack n x, height_sheaf x]
  have x' := Bdl.pack n.1 x; have y' := Bdl.pack n.1 y
  refine eq_of_le ?_ (by simp [n.1, x, y, x', y', p.packs.pack_sup i.base j.base]) ?_
  · rw [one x i, one y j]; exact sup_le (pack_mono le_sup_left) (pack_mono le_sup_right)
  · rw [p.height_pack n ((apart_sheaf i).sup_left (apart_sheaf j)), height_sheaf_sup x y, height_sheaf_sup x' y', ← p.packs.pack_inf,
      p.ht_pack n x, p.ht_pack n y, p.ht_pack n (Bdl.inf x y), sub_div, add_div]

variable [Places Ω] {J : Ω.Place → ℝ} {δ : ℝ}

structure IsFactor (J : Ω.Place → ℝ) (δ θ b : ℝ) (V C D V' : Ω.Sub Unit) : Prop extends Subsystem V C D V' where
  ne_top : V ≠ ⊤
  pos : 0 < θ
  degree_le : degree V - degree V' ≤ θ * ((∫ v, J v) + δ)
  van_le {S g d} {R : ℝ} : Copies ∅ S g → On S C → On S V → 0 ≤ R → R ≤ #d * θ →
    van (fun v => R * J v) (source g d C) (power g d V) ≤ (R * δ + b) * (1 - rk (power g d V))

namespace Over
variable (h : Over k T)
include h

omit [Places Ω] in
theorem exists_proper {I : Ω.Sheaf Unit} (m : images T I) :
    ∃ (κ : Type) (_ : Finite κ) (_ : Nonempty κ) (Y : Ω.Sub κ) (f : Mat κ Unit), T Y ∧ rk Y < Nat.card κ ∧ (sheaf Y).map f = I := by
  obtain ⟨κ, _, Y, f, t, -, rfl⟩ := m
  refine ⟨κ ⊕ Unit, inferInstance, inferInstance, Y.prod ⊥, f.comp .fst, by in_class, ?_, ?_⟩
  · simp [Nat.card_sum]; linarith [rk_le_card Y]
  · rw [sheaf_prod (h.bdl t) Bdl.bot, ← Lin.Sub.map_map]; congr 1; ext x
    exact ⟨by rintro ⟨y, m, rfl⟩; exact m.1, fun m => mem_map.2 ⟨Sum.elim x 0, by simpa, by simp⟩⟩

theorem exists_lattice {I : ℕ → Ω.Sheaf Unit} (m : ∀ n, images T (I n)) (t : TendsTo I J) (p : 0 < δ) :
    ∃ I : Ω.Sheaf Unit, images T I ∧ sat I = ⊤ ∧ lenMod J I ≤ δ ∧ height I < (∫ v, J v) + δ := by
  obtain ⟨n, small, low⟩ := (((t.lenMod.add (t.cork.mul_const (∫ v, J v))).eventually_le_const (u := δ) (by simpa)).and
    (t.height.eventually_lt_const (lt_add_of_pos_right _ p))).exists
  obtain ⟨C, c, e⟩ := h.rich.exists_isCompl (h.old (sat_of_images (m n)))
  have b := h.neutral c
  have r : rk C = sheafCorank (I n) := by have := rk_sup_add_inf (sat (I n)) C; simp [e.sup_eq_top, e.inf_eq_bot] at this; rw [sheafCorank_unit]; linarith
  refine ⟨I n ⊔ sheaf C, Class.sup _ (m n) (images_sheaf (h.le c)), by simp [b.1, e.sup_eq_top], ?_, ?_⟩
  · grw [lenMod_sup_le t.integrable, lenMod_sheaf t.nonneg b.1, r, small]
  · linarith [height_sup_le (I n) (sheaf C), height_neutral b]

theorem exists_pair {I : Ω.Sheaf Unit} (m : images T I) (s : sat I = ⊤) : ∃ (V C : Ω.Sub Unit) (n : ℝ), T V ∧ k C ∧ 0 < n ∧ V ≠ ⊤ ∧ V ⊔ C = ⊤ ∧
    ht V - ht (V ⊓ C) = height I / n ∧ ∀ v a, tail (sheaf C ⊔ sheaf V) v a = tail I v a / n := by
  obtain ⟨κ, _, _, Y, f, t, lt, rfl⟩ := h.exists_proper m
  obtain ⟨Φ, p, m, i⟩ : ∃ Φ : Ω.Sub (κ ⊕ Unit), IsPacking Φ ∧ k Φ ∧ Indep Y Φ := by
    obtain ⟨Φ, p, m⟩ := h.rich.packings κ
    obtain ⟨g, i⟩ := exists_indep Y Φ
    exact ⟨_, p.perm g, k.perm_mem g m, i⟩
  have n := h.neutral m; have y := h.bdl t
  have j : Indep (ker f : Ω.Sub κ) Φ := by indep
  have pos : (0 : ℝ) < Nat.card κ := mod_cast Nat.card_pos
  have top : Y ⊔ ker f = ⊤ := by simpa [y, Lin.Sub.comap_map] using congr(Lin.Sub.comap f $s)
  refine ⟨pack Φ Y, pack Φ (ker f), Nat.card κ, T.pack (h.le m) t, k.toClass.pack m (by in_class), pos, fun e => ?_, ?_, ?_, fun v a => ?_⟩
  · simpa [← p.rk_pack i, e] using (div_lt_one pos).2 lt
  · rw [← p.packs.pack_sup i.base j.base, top, p.packs.pack_top]
  · rw [← p.packs.pack_inf, p.ht_pack n y, p.ht_pack n (by in_class), height_map_sheaf f y, sub_div]
  · have e : (sheaf Y ⊔ ker f).map f = (sheaf Y).map f := by rw [← Lin.Sub.comap_map, (Lin.Sub.gc f).l_u_l_eq_l]
    have := tail_map_of_neutral (F := sheaf Y ⊔ ker f) f Neutral.top (by simp) (by simp) v a
    rw [e, sheafCorank, s] at this
    rw [sup_comm, sheaf_pack_sup p n y (by in_class) i j, p.tail_pack n ((apart_sheaf i).sup_left (apart_sheaf j))]
    simp [sheafCorank, y, top] at this; simp [this]

theorem exists_factor {I : ℕ → Ω.Sheaf Unit} (m : ∀ n, images T (I n)) (t : TendsTo I J) (p : 0 < δ) :
    ∃ θ b V C D V', IsFactor J δ θ b V C D V' ∧ T V ∧ k C ∧ k D ∧ T V' := by
  obtain ⟨I, m, s, small, low⟩ := h.exists_lattice m t p
  obtain ⟨V, C, n, v, c, n0, ne, top, deg, tails⟩ := h.exists_pair m s
  obtain ⟨D, d, e⟩ := h.rich.exists_isCompl (le_baseConstantPart c)
  have : Tendsto (fun β : ℝ => (1 - β) * ((∫ v, J v) + δ)) (𝓝 0) (𝓝 ((∫ v, J v) + δ)) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
  obtain ⟨β, β0, le, β1⟩ := ((this.eventually_const_le low).and (eventually_lt_nhds one_pos)).exists_gt
  have v' : T (V ⊓ C ⊔ D) := T.sup (T.inf v (h.le c)) (h.le d)
  have e0 := corank_pos ne; have := sub_pos.2 β1
  have r₁ := rk_sup_add_inf C D; have r₂ := rk_sup_add_inf V C; have r₃ := rk_sup_add_inf (V ⊓ C) D
  simp [e.sup_eq_top, e.inf_eq_bot, top, inf_assoc] at r₁ r₂ r₃
  have r : rk (V ⊓ C ⊔ D) = rk V := by linarith
  refine ⟨(1 - β) * (n * (1 - rk V))⁻¹, (∫ v, J v) / β, V, C, D, _,
    ⟨⟨le_sup_left, le_sup_right, e.symm.inf_eq_bot.le, by linarith, r⟩, ne, by positivity, ?_, fun g oC oV R0 l => ?_⟩, v, c, d, v'⟩
  · have k := ht_inf_neutral (h.bdl v') (h.neutral c)
    rw [sup_inf_assoc_of_le _ inf_le_right, e.symm.inf_eq_bot, sup_bot_eq] at k
    grw [degree, degree, r, ← sub_div, ← k, deg, le]; field_simp; rfl
  · grw [van_power_le (I := I) ⟨t.1, t.2⟩ g oC oV (h.neutral c).1 (h.bdl v) (fun v a => by rw [tails]; field_simp) β0 β1.le R0 l,
      corank_power g oV, small]

end Over
end Maass.Descent.Systems
