import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Edge.RayToGrid

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Rays.Edge
open CategoryTheory RamanujanBound Generic QuaternionForms Finset
open Transport.Frame (gauge_eq)
open scoped ENNReal

variable {P K : Type} [Grand.Limit.Divisors P] [GaussianFoundations.Laurent.OpField K] {d n A : ℕ} {𝕏 : Summit.Model P d} {𝕐 : 𝕏.Over} {H : (convex P).Convex}
  {V : GrMod (𝕐.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} {U X Y X' Y' : Generic.Part V} {a b c e g h q v w x : Deg H} {s t : 𝕐.all.Alg H} {u ξ ζ : Subring.center (𝕐.all.Alg H)}
  {𝓡 : Set (Deg H)} {𝔸 : Axes (𝕐.all.deg H) d}

theorem IsClean.more (k : IsClean U a b) (l : U.row a ≤ X.row a) {η} (gap : (d + 1) * Rk (X.row b) (U.row b) ≤ η) :
    ∃ s : Fin (d + 1) → _, (∀ j, s j ∈ 𝕐.all.deg H (b - a)) ∧ Rk (⨅ j, (X.row b).comap (V.act a b (s j)).hom) (X.row a) ≤ η := by
  obtain ⟨s, deg, le⟩ : ∃ s : Fin (d + 1) → 𝕐.all.Alg H, (∀ j, s j ∈ 𝕐.all.deg H (b - a)) ∧ ⨅ j, (U.row b).comap (V.act a b (s j)).hom ≤ U.row a := k.elim fun s k => ⟨fun j => (s j).1, k⟩
  have := rk_inf (s := s) (Z := ⨅ j, (X.row b).comap (V.act a b (s j)).hom) (Z' := X.row b) (T := U.row b) fun j _ m => by rw [Submodule.mem_iInf] at m; exact m j
  exact ⟨s, deg, by grw [← gap, Rk.anti_right (le.trans l), this]⟩

variable (d A) in
set_option maxHeartbeats 3200000 in
theorem exists_grid [NeZero d] : ∃ C : ℕ, ∀ {P K : Type} [Grand.Limit.Divisors P] [GaussianFoundations.Laurent.OpField K] [Algebra ℚ Kᵐᵒᵖ] {𝕏 : Summit.Model P d} {𝕐 : 𝕏.Over} {H}
    {V : GrMod (𝕐.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} {X Y : Generic.Part V} {𝔸 : Axes (𝕐.all.deg H) d} {g v w x u ξ n η} {𝓡 : Set (Deg H)}, letI N := 2 * (d + 1) * (n + 1)
    IsLean V → (∀ a, Nef a → X.row a ≤ Y.row a) → 0 < n → IsShort n X (last d A • 𝔸.h) η → IsTiny 𝔸.h N w → IsTiny 𝔸.h N g → A • 𝔸.h ∈ 𝓡 →
    (∀ c ∈ 𝓡, (Nef (c - 𝔸.h) ∧ Nef (A • 𝔸.h - c)) ∧ ∀ j < (d + 1) * last d A, koszul 𝔸 (Y.mod X) (c + j • 𝔸.h) ≤ η ∧ koszul 𝔸 (Generic.Part.mod ⊤ Y) (c + j • 𝔸.h) ≤ η) →
    Ignores N ((d + 1) * (A + 1)) V 𝔸.h v w u (insert (A • 𝔸.h + g) 𝓡) η → SmallSectionAnnihilates X Y (A • 𝔸.h) g 𝔸.h ((d + 1) • last d A • 𝔸.h) x ξ η → ξ.1 ∈ 𝕐.all.deg H x → Nef x → Nef (w + v - x) →
      ∃ X' ζ, Spreads A X Y X' (grown Y 𝓡) (w + v) 𝔸.h x ξ ζ 𝓡 (C * η) := by
  obtain ⟨⟨G, eG⟩, C₂, e₂⟩ := And.intro (exists_eq (a' := (d + 1) ^ (2 * d * last d A) * ((d + 1) ^ 2 + 1))) (exists_eq (a' := (d + 2) ^ ((d + 1) * last d A)))
  obtain ⟨C₁, e₁⟩ := exists_eq (a' := A * G + (d + 1) * (d + 4))
  obtain ⟨C₃, e₃⟩ := exists_eq (a' := (d + 1) * (2 * C₁ + C₂ + (d + 4)))
  refine ⟨(d + 1) * C₃ + C₃ + 2 * C₁ + C₂, ?_⟩
  intro P K _ _ _ 𝕏 𝕐 H V X Y 𝔸 g v w x u ξ n η 𝓡 lean le n0 short tw tg final rows ⟨mu, onto, γ, tγ, t, mt, factor, first, second⟩ ⟨e, ce, σ, mσ, s, ms, y, my, same, misses, dies⟩ mξ cx less
  have two : 2 ≤ 2 * (d + 1) * (n + 1) := by rw [mul_assoc]; exact Nat.le_mul_of_pos_right _ (by positivity)
  obtain ⟨B, eB, big⟩ : ∃ B, (d + 1) * (A + 1) = B ∧ A + 1 ≤ B := ⟨_, rfl, Nat.le_mul_of_pos_left _ d.succ_pos⟩
  obtain ⟨z, mz, green⟩ := short.exists_onto lean ⟨n0, by unfold last; positivity⟩ tw.1 tw.2 rfl
  have ch : Nef 𝔸.h := (tw.gap 0).of
  have tors {c} (i : c ∈ 𝓡) {X Y : Generic.Part V} (l) := (torsion_le (X := X) (Y := Y) (𝔸 := 𝔸) (a := c) (n := (d + 1) * last d A) (q := (d + 1) • last d A • 𝔸.h) (η := η)
    ((rows c i).1.1.add ch).of l).trans_eq (show _ = C₂ * η by simp [e₂])
  replace tors {c} (i : c ∈ 𝓡) := And.intro (tors i ((rows c i).2 · · |>.1)) ((Rk.mono_left (le_inf le_top le_rfl)).trans (tors i ((rows c i).2 · · |>.2)))
  replace green {a b} (e p l) := (@green a b e p l).trans_eq (show _ = G * η by rw [eG]; push_cast; ring)
  replace rows (c i) := (rows c i).1
  rw [last, eB] at short green tors dies; rw [eB] at onto factor first second
  generalize 𝔸.h = h at *
  let S (U : Generic.Part V) := nefHull U ((d + 1) • (2 * B) • h); let T (U) := wide (S U) (B • (h + w)) (B • v) γ (u.1 ^ B) t
  have mono {U : Generic.Part V} (l : ∀ a, Nef a → X.row a ≤ U.row a) (a) : (S X).row a ≤ (S U).row a := fun _ k =>
    mem_hull.2 fun q i s m => l q (Nef.add i (short.nef.times (d + 1))).of (mem_hull.1 k q i s m)
  have more (a) : (T X).row a ≤ (T Y).row a := fun _ k => mem_hull.2 fun q i s m => Submodule.map_mono (mono le _) (mem_hull.1 k q i s m)
  have shorts {U : Generic.Part V} (l : ∀ a, Nef a → X.row a ≤ U.row a) : IsShort n U ((2 * B) • h) η :=
    { short with size := (mul_le_mul_right (Rk.anti_right (l _ short.nef)) _).trans short.size }
  have room {g} (k : IsTiny h (2 * (d + 1) * (n + 1)) g) {j} (l : j ≤ B) : Nef ((2 * B) • h - ((d + 1) * (n + 1)) • j • g) :=
    (((k.gap ((d + 1) * (n + 1)) (by rw [mul_assoc]; omega)).times j).add (ch.gap (2 * B) j)).of
  have box {c} (l : Nef ((A + 1) • h - c)) {j} (i : j ≤ A) : Nef (B • (h + w) - (c + j • w)) := ((l.add (ch.gap B (A + 1))).add (tw.1.gap B j)).of
  have top : Nef ((2 * B) • h - B • (h + w)) := ((tw.gap 1).times B).of
  have into (U) {c} (l : Nef ((A + 1) • h - c)) {j} (i : j ≤ A) : (S U).row (c + j • w) ≤ (T U).row _ := le_wide (factor _ (box l i))
  have inside (U) {c} (l : Nef ((A + 1) • h - c)) : (S U).row c ≤ (T U).row c := le_wide (factor _ (box l A.zero_le).of)
  have range {c} (i : c ∈ insert (A • h + g) 𝓡) : Nef (c - h) ∧ Nef ((A + 1) • h - c) := by
    obtain rfl | i := i; exacts [⟨((rows _ final).1.add tg.1).of, (tg.gap 1).of⟩, (rows c i).imp_right fun k => (k.add ch).of]
  have power {c} (i : c ∈ insert (A • h + g) 𝓡) {j} (l : j ≤ A) : cokernelRank (S X) c (c + j • w) (z.1 ^ j) ≤ j * (G * η) := by
    induction j with
    | zero => rw [zero_smul, add_zero]; simp [cokernelRank]
    | succ j ih =>
    grw [pow_succ', cokernelRank_mul (SetLike.pow_mem_graded j mz) rfl (keeps (S X) mz (by module)), ih (by omega), green (by module) ((range i).1.add (tw.1.times (j + 1))).of (top.add (box (range i).2 l)).of]
    exact le_of_eq (by push_cast; ring)
  have inj {U : Generic.Part V} (le : ∀ a, Nef a → X.row a ≤ U.row a) {c} (i : c ∈ insert (A • h + g) 𝓡) {j} (l : j ≤ A) : kern (S U) (T U) c (c + j • (w + v)) ((u * z).1 ^ j) ≤ C₁ * η := by
    have cv : Nef c := ((range i).1.add ch).of
    grw [show (u * z).1 ^ j = u.1 ^ j * z.1 ^ j from congrArg Subtype.val (mul_pow u z j), kern_mul (S U) (SetLike.pow_mem_graded j mz) rfl,
      kern_wide (clean_nefHull (cv.add (tw.1.times j)) (box (range i).2 l) top) mu mt (by omega) (by module), second,
      (shorts le).kern_le ((ch.add tw.1).times B) top tγ.1 (room tγ (j := 1) (by omega)).of mt rfl,
      (shorts le).kern_le cv (top.add (box (range i).2 A.zero_le)).of (tw.1.times j) (room tw (by omega)) (SetLike.pow_mem_graded j mz) rfl,
      show cokernelRank (S U) _ _ t ≤ η from (Rk.anti_right le_sup_left).trans first, cokernelRank_mono (mono le _), power i l, l, e₁]
    exact le_of_eq (by push_cast; ring)
  have pass {c} (i : c ∈ insert (A • h + g) 𝓡) {j} (l : j ≤ A) {Z} (k : (T X).row (c + j • (w + v)) ≤ Z) :
      Rk ((T Y).row _) Z ≤ C₁ * η + (C₁ * η + Rk ((S Y).row c) (Z.comap (V.act c _ ((u * z).1 ^ j)).hom)) := by
    refine (through (S Y) (more _) k).trans (add_le_add ?_ (add_le_add (inj le i l) le_rfl))
    rw [show (u * z).1 ^ j = u.1 ^ j * z.1 ^ j from congrArg Subtype.val (mul_pow u z j), smul_add j, ← add_assoc]
    grw [cokernelRank_mul (SetLike.pow_mem_graded j mz) rfl ((into X (range i).2 l).trans (keeps _ (SetLike.pow_mem_graded j mu) rfl)), power i l,
      show cokernelRank (T X) _ _ (u.1 ^ j) ≤ η from (Rk.anti_right le_sup_left).trans (onto c i j (by omega)), l, e₁]
    exact le_iff_exists_add.2 ⟨(d ^ 2 + 5 * d + 3) * η, by push_cast; ring⟩
  let N : Generic.Part V := ⟨fun a => ((T X).row (a + x)).comap (V.act a _ ξ).hom, fun a b s m v i => Submodule.mem_comap.2 <| Submodule.mem_comap.2 <|
    Set.mem_of_eq_of_mem (act_central ξ mξ m rfl v) (keeps (a := a + x) (b := b + x) (T X) m (by abel) i)⟩
  have dead : Rk ((S Y).row (A • h)) ((N.row (A • h + g)).comap (V.act _ _ s).hom) ≤ C₂ * η + η := by
    refine (Rk.triangle ..).trans (add_le_add (tors final).2 ((Rk.anti_right ?_).trans dies))
    rw [← Submodule.comap_comp, ← act_mul ms rfl, same, act_mul mσ rfl, Submodule.comap_comp]
    exact Submodule.comap_mono ((inside X (c := A • h + e) ce.of).trans (keeps (T X) (b := A • h + g + x) my (by abel)))
  let X' : Generic.Part V := ⟨fun a => ((T Y).row (a - x)).map (V.act _ a ξ).hom ⊔ (T X).row a, fun a b s m => sup_le (by
    rintro _ ⟨v, i, rfl⟩
    exact Submodule.mem_sup_left ⟨_, keeps _ m (by abel) i, act_central ξ mξ (by rwa [sub_sub_sub_cancel_right]) (sub_add_cancel ..) v⟩) (((T X).keeps m).trans (Submodule.comap_mono le_sup_right))⟩
  have clean {a b} (p : Nef a) (k : Nef (b - a)) (l : Nef ((A + 1) • (h + (w + v)) - b)) : IsClean (T X) a b :=
    clean_hull k (forall_eq.2 (((l.times (d + 1)).add (p.times d)).of (by rw [← eB]; module)))
  have gap {a} (p : Nef a) (l : Nef (A • (h + (w + v)) - a)) : Rk (X'.row a) ((T X).row a) ≤ C₃ * η := by
    grw [(clean (b := A • h + g + A • (w + v) + x) p ((l.add tg.1).add cx).of ((tg.gap 1).add less).of).le fun _ m => X'.keeps m, Rk.sup_self, add_sub_cancel_right, Rk.map_left,
      pass (.inl rfl) le_rfl (Z := N.row _) (keeps _ mξ rfl), 
      Rk.anti_right (keeps N (a := A • h + g) (s := (u * z).1 ^ A) (g := A • (w + v)) (SetLike.pow_mem_graded A (add_comm v w ▸ SetLike.mul_mem_graded mu mz)) rfl),
      through (a := A • h) (s := s) (S Y) (mono le _) ((inside X (range (.inl rfl)).2).trans (keeps _ mξ rfl)), dead,
      (shorts le).kern_le (ch.times A) (ch.gap _ _) tg.1 (room tg (j := 1) (by omega)).of ms rfl, cokernelRank_mono (mono le _), cokernelRank_mono (le_nefHull (U := X) _), misses, e₃]
    exact le_of_eq (by push_cast; ring)
  have under {c : ℕ} {x} (l : x ≤ c * η) (k : c ≤ (d + 1) * C₃ + C₃ + 2 * C₁ + C₂ := by omega) : x ≤ ((d + 1) * C₃ + C₃ + 2 * C₁ + C₂ : ℕ) * η := by grw [← k, l]
  refine ⟨X', u * z, add_comm v w ▸ SetLike.mul_mem_graded mu mz, fun c i => ⟨(le_nefHull _).trans ((inside X (range (.inr i)).2).trans le_sup_right), le_grown i⟩, ?_, fun a => ?_,
    fun a b p k l => (clean p k (((l.add ch).add less).add cx).of).more (X := X') le_sup_right (under (c := (d + 1) * C₃) ?_)⟩
  · rintro c i j l _ rfl
    refine ⟨under (c := C₃ + C₁ + C₂) ?_, under (c := 2 * C₁ + C₂) ?_⟩
    · refine (Rk.triangle ..).trans ((add_le_add ((Rk.inf_inf ..).trans (add_le_add (Rk.self _).le ((Rk.triangle ..).trans (add_le_add ((Rk.comap_le ..).trans
        (gap (((rows c i).1.add ch).add ((less.add cx).times j)).of ((rows c i).2.add ((less.add cx).gap A j)).of)) (inj (fun _ _ => le_rfl) (.inr i) l))))) (tors i).1).trans_eq (by push_cast; ring))
    grw [Rk.mono_left (grown_le (fun c i => (le_nefHull _).trans (inside Y (range (.inr i)).2)) _), pass (.inr i) l (le_sup_of_le_right le_sup_right),
      Rk.anti_right (Submodule.map_le_iff_le_comap.1 le_sup_left), (tors i).2]
    exact le_of_eq (by push_cast; ring)
  · obtain ⟨b, rfl⟩ : ∃ b, b - x = a := ⟨_, add_sub_cancel_right a x⟩
    rw [sub_add_cancel]; exact (grown_le (fun c i => (le_nefHull _).trans (inside Y (range (.inr i)).2)) _).trans (Submodule.map_le_iff_le_comap.1 le_sup_left)
  grw [gap (a := b) (p.add k).of l]; exact le_of_eq (by push_cast; ring)

end FormsAsCovers.Summit.Prime.Rays.Edge
