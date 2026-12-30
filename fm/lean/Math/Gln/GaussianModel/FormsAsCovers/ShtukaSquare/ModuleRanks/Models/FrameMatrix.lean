import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.Models.NegligibleVectors

namespace FormsAsCovers.Blur.ModuleRanks.Models
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Filter Topology Grand Grand.Variety FormsAsCovers.Blur.True
open GaussianFoundations.TestsBoundedBy (even odd)
variable {K E F F' : Type} [OpField K] [OpField E] [OpField F] [OpField F'] {x : E →ₒ F} {ω ω' : ℕ → ℝ} {P P' P'' z : ℕ → F} {e e' e'' c : ℕ → E}
  {f f' : UltraPower F late} {ζ ζ' : UltraPower E late}

theorem mk_mul (a b : ℕ → F) : UltraPower.mk late (fun m => a m * b m) = .mk late a * .mk late b := map_mul (UltraPower.mk late) a b
theorem mk_sub (a b : ℕ → F) : UltraPower.mk late (fun m => a m - b m) = .mk late a - .mk late b := map_sub (UltraPower.mk late) a b

theorem apart_move {a : E} {b : F} (h : a ⫫ b) (J) : move J a ⫫ move J b :=
  let ⟨_, l, k⟩ := h; (lies_move J l).apart (lies_move J k) (Set.disjoint_image_of_injective J.injective disjoint_compl_right)

namespace Carries

theorem null (h : Carries x ω P P' e (.mk late z) (.mk late c)) (share : ∀ᶠ m in late, ‖P m‖ ≤ ω m) :
    Null x ω fun m => ev (z m) * od (P m) - od (P' m) * x (c m) := by
  obtain ⟨-, z', c', a, b, h⟩ := h
  refine ((h.add (.of_left (z := (od <| P ·)) (z' := fun m => ev (z m - z' m)) (by simpa only [norm_hom]) (by rw [← ev_mk, mk_sub, a]; simp)
    fun _ => apart_even_odd₂ ..)).add (.of_right (c := fun m => c' m - c m) h.nonneg (by rw [mk_sub, b, sub_self]) (od <| P' ·))).congr fun m => ?_
  simp only [map_sub]; noncomm_ring

theorem of_null (idem : ∀ m, e m * e m = e m) (fix : ∀ m, P' m * x (e m) = P' m) (h : Null x ω fun m => ev (z m) * od (P m) - od (P' m) * x (c m)) :
    Carries x ω P P' e (.mk late z) (od (.mk late e) * .mk late c) :=
  ⟨by rw [← mul_assoc, ← map_mul, ← mk_mul]; simp only [idem], z, fun m => od (e m) * c m, rfl, by rw [mk_mul, oddEmbedding_mk],
    h.congr fun m => by rw [map_mul, map_oddEmbedding, ← mul_assoc, ← map_mul od, fix]⟩

theorem unique (h : Carries x ω P P' e f ζ) (k : Carries x ω P P' e f ζ') (share : ∀ᶠ m in late, ‖P m‖ ≤ ω m) (inj : Embeds x ω P' e) : ζ = ζ' := by
  obtain ⟨a, z, c, rfl, rfl, h⟩ := h
  obtain ⟨c', rfl⟩ := UltraPower.mk_surjective late ζ'
  have := inj.od.eq_zero (c := fun m => c m - c' m) (((k.null share).add (h.mul_left (-1))).congr fun m => by simp [mul_sub]; abel)
  rwa [← oddEmbedding_mk, mk_sub, mul_sub, a, k.1, sub_eq_zero] at this

theorem add : Carries x ω P P' e f ζ → Carries x ω P P' e f' ζ' → Carries x ω P P' e (f + f') (ζ + ζ') := by
  rintro ⟨a, z, c, rfl, rfl, h⟩ ⟨a', z', c', rfl, rfl, h'⟩
  exact ⟨by rw [mul_add, a, a'], _, _, map_add _ z z', map_add _ c c', (h.add h').congr fun m => by simp only [Pi.add_apply, map_add]; noncomm_ring⟩

theorem neg : Carries x ω P P' e f ζ → Carries x ω P P' e (-f) (-ζ) := by
  rintro ⟨a, z, c, rfl, rfl, h⟩
  exact ⟨by rw [mul_neg, a], _, _, map_neg _ z, map_neg _ c, (h.mul_left (-1)).congr fun m => by simp; abel⟩

theorem zero (pos : ∀ᶠ m in late, 0 ≤ ω m) : Carries x ω P P' e 0 0 :=
  ⟨mul_zero _, 0, 0, map_zero _, map_zero _, (Null.of_right (x := x) pos (map_zero _) 0).congr (by simp)⟩

theorem mul : Carries x ω P' P'' e'' f ζ → Carries x ω P P' e' f' ζ' → Carries x ω P P'' e'' (f * f') (ζ * ζ') := by
  rintro ⟨a, z, c, rfl, rfl, h⟩ ⟨-, z', c', rfl, rfl, h'⟩
  exact ⟨by rw [← mul_assoc, a], _, _, mk_mul z z', mk_mul c c', ((h.mul_right c').add (h'.mul_left (ev <| z ·))).congr fun m => by simp only [map_mul]; noncomm_ring⟩

theorem other (h : Embeds x ω P e) (ζ) : Carries x ω P P e (UltraPower.map late x ζ) (ev ζ * od (.mk late e)) := by
  obtain ⟨c, rfl⟩ := UltraPower.mk_surjective late ζ
  rw [commute_evenEmbedding_oddEmbedding, UltraPower.map_mk, ev_mk]
  exact of_null h.idem h.fix ((Null.of_right (x := x) (h.share.mono fun _ => (norm_nonneg _).trans) (map_zero _) 0).congr fun m => by
    rw [map_ev, commute_evenEmbedding_oddEmbedding]; simp)

theorem sandwich (h : Carries x ω P P' e f ζ) (a b) : Carries x ω P P' e (UltraPower.map late x a * f * UltraPower.map late x b) (ev a * ζ * ev b) := by
  obtain ⟨fix, z, c, rfl, rfl, h⟩ := h
  obtain ⟨a, rfl⟩ := UltraPower.mk_surjective late a
  obtain ⟨b, rfl⟩ := UltraPower.mk_surjective late b
  refine ⟨by rw [← mul_assoc, ← (commute_evenEmbedding_oddEmbedding ..).left_comm, fix], fun m => x (a m) * z m * x (b m), fun m => ev (a m) * c m * ev (b m), by simp only [mk_mul, UltraPower.map_mk],
    by simp only [mk_mul, ev_mk], ((h.mul_right (ev <| b ·)).mul_left fun m => ev (x (a m))).congr fun m => ?_⟩
  simp only [map_mul, map_ev, mul_sub, sub_mul, mul_assoc, (commute_evenEmbedding_oddEmbedding (x (b m)) _).eq, (commute_evenEmbedding_oddEmbedding (x (a m)) (P' m)).left_comm]

theorem one (h : Embeds x ω P e) : Carries x ω P P e 1 (od (.mk late e)) := by simpa using other h 1

theorem tensor {u : ℕ → F} (h : Carries x ω P P' e f ζ) (share : ∀ᶠ m in late, ‖P m‖ ≤ ω m) (a : ∀ m, P m ⫫ u m ∧ P' m ⫫ u m) (b : ζ ⫫ (od <| u ·))
    (l : ∀ᶠ m in late, ‖u m‖ * ω m ≤ ω' m) (θ : ℕ → F) : Carries x ω' (fun m => θ m * (u m * P m)) (fun m => θ m * (u m * P' m)) e f ζ := by
  obtain ⟨z, rfl⟩ := UltraPower.mk_surjective late f
  obtain ⟨c, rfl, off⟩ := UltraPower.exists_mk_apart late b
  refine ⟨h.1, z, c, rfl, rfl, fun η p => ?_⟩
  filter_upwards [(h.null share).small p, l] with m h l
  have := (h.tensor (u := od (u m)) (((apart_even_odd₂ ..).mul (apart_move (a m).1 _)).sub ((apart_move (a m).2 _).mul
    (x.apart ((off.symm.apply m).symm.apply m))))).mul_left (od (θ m))
  convert! this.weaken (δ' := η * ω' m) (by rw [norm_hom]; nlinarith) le_rfl using 0
  simp only [Small, map_mul, mul_sub, mul_assoc, (commute_evenEmbedding_oddEmbedding (z m) _).left_comm]

theorem left (h : Carries x ω P P' e f ζ) (θ : ℕ → F) : Carries x ω (fun m => θ m * P m) (fun m => θ m * P' m) e f ζ := by
  obtain ⟨a, z, c, rfl, rfl, h⟩ := h
  exact ⟨a, z, c, rfl, rfl, (h.mul_left (od <| θ ·)).congr fun m => by simp only [map_mul, mul_sub, mul_assoc, (commute_evenEmbedding_oddEmbedding (z m) _).left_comm]⟩

theorem map {x' : K →ₒ F'} (h : Carries x ω P P' e f ζ) (φ : ℕ → F →ₒ F') (ψ : ℕ → E →ₒ K) (eq : ∀ m c, φ m (x c) = x' (ψ m c))
    {Φ : UltraPower F late → UltraPower F' late} {Ψ : UltraPower E late →ₒ UltraPower K late} (a : ∀ z, Φ (.mk late z) = .mk late fun m => φ m (z m))
    (b : ∀ c, Ψ (.mk late c) = .mk late fun m => ψ m (c m)) : Carries x' ω (fun m => φ m (P m)) (fun m => φ m (P' m)) (fun m => ψ m (e m)) (Φ f) (Ψ ζ) := by
  obtain ⟨k, z, c, rfl, rfl, h⟩ := h
  exact ⟨by rw [← b, ← map_oddEmbedding, ← map_mul, k], _, _, (a z).symm, (b c).symm, (h.map φ ψ eq).congr fun m => by simp only [map_sub, map_mul, map_ev, map_oddEmbedding, eq]⟩

theorem lies {S T : Set Site} (h : Carries x ω P P' e f ζ) (share : ∀ᶠ m in late, ‖P m‖ ≤ ω m) (inj : Embeds x ω P' e) (count : T.Countable)
    (l : Lies T P) (l' : Lies T P') (le : Lies T e) (k : Lies S f) : Lies (even '' S ∪ odd '' T) ζ := by
  obtain ⟨S', sub, c', k⟩ := k.exists_countable
  refine ⟨even '' S' ∪ odd '' T, by gcongr, (c'.image _).union (count.image _), fun g fix => unique ?_ h share inj⟩
  have same {R : Type} [OpField R] {a : R} (l : Lies T a) : g • od a = od a := (lies_move _ l).fixed fun s m => fix s (.inr m)
  obtain ⟨a, z, c, rfl, rfl, h⟩ := h
  refine ⟨by rw [← same (UltraPower.lies_mk late le.apply), ← smul_mul', a], z, _, rfl, (UltraPower.smul_mk ..).symm, ((h.copy g).add
    (.of_left (z := (od <| P ·)) (z' := fun m => ev (z m) - g • ev (z m)) (by simpa only [norm_hom]) ?_ fun m => ?_)).congr fun m => ?_⟩
  · rw [mk_sub, ← UltraPower.smul_mk, ← ev_mk, sub_eq_zero]; exact ((lies_move _ k).fixed fun s m => fix s (.inl m)).symm
  · exact (apart_even_odd₂ ..).sub (same (l.apply m) ▸ (apart_even_odd₂ (z m) (P m)).smul g)
  · simp only [smul_sub, smul_mul', same (l.apply m), same (l'.apply m), map_smul]; noncomm_ring

end Carries

theorem exists_flip : ∃ g : 𝔖, (∀ s, g (even s) = even s) ∧ (∀ s, g (odd (odd s)) = odd (even s)) ∧ ∀ {R : Type} [OpField R] (a b : R), g • ev a = ev a ∧ g • od (ev a * od b) = od (ev b * od a) := by
  obtain ⟨g, g₁, g₂, g₃⟩ := exists_swap (even.trans odd) (odd.trans odd) fun _ _ => odd.injective.ne (even_ne_odd _ _)
  have fix (s) : g (even s) = even s := g₃ _ (fun _ => (even_ne_odd _ _).symm) fun _ => (even_ne_odd _ _).symm
  refine ⟨g, fix, g₂, fun a b => ⟨smul_move fix _, ?_⟩⟩
  rw [commute_evenEmbedding_oddEmbedding b, map_mul, map_mul, smul_mul']; simp only [ev, od, moveHom_apply, move_move']; rw [smul_move g₁, smul_move g₂]

theorem Carries.flip {Q Q' : ℕ → F} (h : Carries x ω (fun m => ev (P m) * od (Q m)) (fun m => ev (P' m) * od (Q' m)) (fun m => ev (e m) * od (e' m)) f ζ) :
    Carries x ω (fun m => ev (Q m) * od (P m)) (fun m => ev (Q' m) * od (P' m)) (fun m => ev (e' m) * od (e m)) f (exists_flip.choose • ζ) := by
  have g {R : Type} [OpField R] := @exists_flip.choose_spec.2.2 R _
  obtain ⟨a, z, c, rfl, rfl, h⟩ := h
  refine ⟨.trans ?_ (congrArg _ a), z, _, rfl, (UltraPower.smul_mk ..).symm, (h.copy exists_flip.choose).congr fun m => ?_⟩
  · simp only [smul_mul', oddEmbedding_mk, UltraPower.smul_mk, (g _ _).2]
  · simp only [smul_sub, smul_mul', (g _ _).2, (g (z m) 0).1, map_smul]

theorem exists_regroup : ∃ g : 𝔖, (∀ s, g (even (even s)) = even s) ∧ (∀ s, g (even (odd s)) = odd (even s) ∧ g (odd s) = odd (odd s)) ∧
    ∀ {F : Type} [OpField F] (s : F), g • ev (ev s) = ev s ∧ g • ev (od s) = od (ev s) ∧ g • od s = od (od s) := by
  refine ⟨GaussianFoundations.TestsBoundedBy.halves.permCongr ((GaussianFoundations.TestsBoundedBy.halves.symm.sumCongr 1).trans ((Equiv.sumAssoc ..).trans (Equiv.sumCongr 1 GaussianFoundations.TestsBoundedBy.halves))),
    by simp [even], by simp [even, odd], fun s => ?_⟩
  simp only [ev, od, moveHom_apply, move_move']
  refine ⟨?_, ?_, ?_⟩ <;> exact smul_move (by simp [even, odd]) s

theorem Carries.factor {k : K →ₒ E} {κ : K →ₒ F} {Q Q' : ℕ → E} {e e' : ℕ → K} {π : UltraPower K late} (same : ∀ a, x (k a) = κ a) (inj : Embeds x ω P' (k <| e ·))
    (thin : ∀ᶠ m in late, 0 < ω' m ∧ ω' m ≤ 1 / 2 ∧ ‖Q m‖ ≤ ω' m ∧ ‖Q' m‖ ≤ ω' m) (idem : ∀ m, e' m * e' m = e' m) (share : ∀ᶠ m in late, ‖P m‖ ≤ ω m)
    (h : Carries x ω P P' (k <| e ·) f ζ)
    (joint : Carries κ (fun m => ω m * ω' m) (fun m => ev (P m) * od (x (Q m))) (fun m => ev (P' m) * od (x (Q' m))) (fun m => ev (e m) * od (e' m)) f π) :
    Carries k ω' Q Q' e' ζ (exists_regroup.choose⁻¹ • π) := by
  have assoc {R : Type} [OpField R] := exists_regroup.choose_spec.2.2 (F := R)
  generalize exists_regroup.choose = g at assoc ⊢
  have g₁ {R : Type} [OpField R] (a : R) : g⁻¹ • ev a = ev (ev a) := inv_smul_eq_iff.2 (assoc a).1.symm
  have g₂ {R : Type} [OpField R] (a b : R) : g⁻¹ • od (ev a * od b) = ev (od a) * od b := by rw [inv_smul_eq_iff, smul_mul', (assoc a).2.1, (assoc b).2.2, map_mul]
  obtain ⟨a, z, b, rfl, rfl, joint⟩ := joint
  obtain ⟨c, rfl⟩ := UltraPower.mk_surjective late ζ
  replace a : ev (od (UltraPower.mk late e)) * od (.mk late e') * g⁻¹ • .mk late b = g⁻¹ • UltraPower.mk late b := by
    rw [← g₂, ← smul_mul', ev_mk, oddEmbedding_mk e', ← mk_mul, a]
  have left : ev (od (UltraPower.mk late e)) * g⁻¹ • .mk late b = g⁻¹ • UltraPower.mk late b := by
    rw [← a, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, ← mk_mul]; simp only [fun m => k.injective ((map_mul ..).trans (inj.idem m))]
  obtain ⟨w, zero, small⟩ := (joint.copy g⁻¹).exists_seq
  choose q q₁ q₂ q₃ using fun m => Variety.exists_gcd (Q m) (Q' m)
  let ξ (m) := ev (od (k (e m)) * c m) * od (Q m) - od (Q' m) * k (ev (od (e m)) * g⁻¹ • b m)
  have eq (m) : ξ m = ev (od (k (e m))) * (ev (c m) * od (Q m) - od (Q' m) * k (g⁻¹ • b m)) := by
    simp only [ξ, map_mul, map_ev, map_oddEmbedding, mul_sub, mul_assoc, (commute_evenEmbedding_oddEmbedding _ (Q' m)).left_comm]
  refine ⟨?_, fun m => od (k (e m)) * c m, fun m => ev (od (e m)) * g⁻¹ • b m, by rw [mk_mul, ← oddEmbedding_mk, h.1],
    by rw [mk_mul, ← ev_mk, ← oddEmbedding_mk, ← UltraPower.smul_mk, left], fun r p => ?_⟩
  · rw [← a, commute_evenEmbedding_oddEmbedding, ← mul_assoc, ← mul_assoc, ← map_mul, ← mk_mul]; simp only [idem]
  have := inj.od.corner (ω' := (2 * ω' ·)) (q := q) (c := fun m => ξ m * k (1 - w m)) (thin.mono fun m h => by refine ⟨?_, ?_, ?_⟩ <;> linarith [q₃ m, h.1, h.2.1, h.2.2.1, h.2.2.2])
    (fun m => .mul_right ⟨ev (c m) * od (Q m) - od (Q' m) * k (g⁻¹ • b m), by
      rw [eq, mul_assoc, mul_sub (od _), ← (commute_evenEmbedding_oddEmbedding ..).left_comm, ← mul_assoc (od _), ← map_mul, ← map_mul, q₁, q₂]⟩ _) (fun η p => ?_) (half_pos p)
  · filter_upwards [this, eventually_rank_le zero p] with m l n
    exact ⟨w m, n, by rw [map_sub, map_one, mul_one_sub] at l; exact l.trans_eq (by ring)⟩
  filter_upwards [small η p, (h.null share).small p, thin, share] with m small h ⟨pos, _, l, _⟩ s
  have ω0 := (norm_nonneg _).trans s
  convert ((Small.of_rank (x := x) small le_rfl).add (((h.const (Q m)).mul_right (k (1 - w m))).mul_left (-1))).weaken
    (δ' := η * (ω m * (2 * ω' m))) (r' := η * (2 * ω' m)) (by nlinarith [mul_nonneg p.le ω0]) (by nlinarith) using 1
  have fix := congrArg (ev <| od ·) (inj.fix m)
  rw [eq, map_mul, map_mul, ← mul_assoc, ← mul_assoc, map_ev, map_oddEmbedding, ← map_mul ev, ← map_mul od, inj.fix]
  simp only [smul_sub, smul_mul', g₁, g₂]
  simp only [map_mul, map_sub, map_ev, map_oddEmbedding, map_one, same, map_smul]; noncomm_ring

end FormsAsCovers.Blur.ModuleRanks.Models
