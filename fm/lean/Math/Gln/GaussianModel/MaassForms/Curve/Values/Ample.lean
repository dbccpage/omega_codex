import Gln.GaussianModel.MaassForms.Curve.Values.Diagonal

noncomputable section

namespace Maass.Values

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Function Curve

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {ι κ : Type} [Finite ι] [Finite κ]
  {C : Curve Ω G P} {T T' : Frame Ω G P} {D E : Divisor G P} {α ψ : Profile G} {A B S X Y : Ω.Sub ι} {w w' ε : ℝ} {x y : P}

variable [IsRich Ω] {F : C.Ground} {N : SubField Ω}

theorem move_cell (m : T ∈ F.frames) (m' : T' ∈ F.frames) (d : Disjoint T'.sites T.sites) (p : ψ.mass < T.width) (l : F.const ≤ N) (h : T.Over N x)
    (k : N (T'.K (E + ψ.about F.base))) : N (T'.K (E + ψ.about x)) := by
  obtain q | q := le_or_gt T'.width (E + ψ.about x).mass
  · exact T'.K_eq_bot.2 q ▸ N.bot
  refine N.closed.of_dist fun ε e => ?_
  have u := T.unit_pos; have u' := T'.unit_pos
  rw [← sub_pos] at p q
  obtain ⟨D, r, mass, free⟩ := F.exists_div (ψ.about x) p.le
  have s := (((Divisor.Uniform.of_finite (Set.finite_singleton D)).smul 1).union (.of_finite (Set.finite_singleton E))).add (.about ψ)
  obtain ⟨α, mul, ⟨lo, hi⟩, -, hi'⟩ := ((C.excess_move_zeros_le s (T'.width + T.width) (show 0 < ε / 4 / T'.unit by positivity)).and
    ((thin_Ioo p).and (thin_Ioo q))).exists
  obtain ⟨B, eq⟩ : ∃ B, (1 - α.mass / D.mass) • D = B := ⟨_, rfl⟩
  rw [← mass] at p hi
  have le : 1 - α.mass / D.mass ≤ 1 := sub_le_self _ (by positivity)
  have b : B.mass = D.mass - α.mass := by rw [← eq, Divisor.mass_smul, max_eq_left (sub_nonneg.2 ((div_le_one p).2 hi.le))]; field_simp
  have below : B ≤ D := eq ▸ fun y => mul_le_of_le_one_left (D.nonneg y) (max_le le zero_le_one)
  let Z (y z : P) := T'.K (E + ψ.about y) ⊓ T.K (B + ψ.about z) ⊔ T'.D T α
  rw [Divisor.mass_add, Divisor.mass_about] at hi'
  replace mul (y z) : exc (Z y z) (Z z y) ≤ T'.unit * T.unit * (ε / 4 / T'.unit * α.mass) := by
    rw [excess_sup_eq_of_le le_sup_right]
    simpa using mul T' m'.1 T m.1 d le_rfl _ ⟨E, .inr rfl, _, ⟨y, rfl⟩, rfl⟩ _ ⟨B, .inl ⟨_, le, D, rfl, eq⟩, _, ⟨z, rfl⟩, rfl⟩
      _ ⟨E, .inr rfl, _, ⟨z, rfl⟩, rfl⟩ _ ⟨B, .inl ⟨_, le, D, rfl, eq⟩, _, ⟨y, rfl⟩, rfl⟩ (le_of_eq (by dsimp only; abel)) α.mass ⟨lo.le, le_rfl⟩
      (by simp; linarith) (by simp; linarith)
  have b : (B + ψ.about F.base).mass = T.width - α.mass := by simp; linarith
  obtain ⟨c, i, n⟩ := F.rich.exists_cancel (old _).bot (Ground.const_K m ((r.mono below).add (F.rational_base.div ψ)))
    (bot_lt_iff_ne_bot.2 (T.K_eq_bot.not.2 (by linarith))) T.countable (On _).bot (T.on_K _) T'.countable
  have off (y z) : On c.newᶜ (Z y z) := by unfold Z; sites [T'.on_K (E + ψ.about y), T.on_K (B + ψ.about z), T'.on_D T α]
  have z : c.down (Z x F.base) = T'.K (E + ψ.about x) := by
    rw [← c.down_inf_source, pow_unit, sup_inf_assoc_of_le _ inf_le_right, Frame.D_inf_K d (by linarith), sup_bot_eq]
    simpa using (c.down_inf_source _).trans (c.down_off (Y := T'.K (E + ψ.about x)) (by sites [T'.on_K (E + ψ.about x)]))
  refine ⟨c.down (Z F.base x), Cancel.In.down (i.mono l) N.bot (N.sup (N.inf k ?_) (l (const_D m' m d α))), ?_⟩
  · exact T.K_add (free.mono_left below) ▸ N.inf (l (Ground.const_K m (r.mono below))) (h ψ)
  · refine (z ▸ c.dist_down_le (off x F.base) (off F.base x)).trans_lt ?_
    rw [T.rk_K_of_le (by linarith), b, rk_bot, sub_zero, sub_sub_cancel, dist_eq_excess_add_excess]
    grw [mul, mul]; field_simp; norm_num

theorem over_of_frame (m : T ∈ F.frames) (p : 0 < T.width) (l : F.const ≤ N) (h : T.Over N x) (m' : T' ∈ F.frames) : T'.Over N x := fun ψ => by
  obtain ⟨g, d⟩ := Site.exists_disjoint T.countable T'.countable
  obtain ⟨n, q, z⟩ := (((tendsto_const_div_atTop_nhds_zero_nat ψ.mass).eventually_lt_const p).and (eventually_ne_atTop 0)).exists
  obtain ⟨γ, q, e⟩ : ∃ γ : Profile G, γ.mass < T.width ∧ ψ.about x = 0 + n • γ.about x :=
    ⟨(n : ℝ)⁻¹ • ψ, by simpa [inv_mul_eq_div], by ext; simp [Divisor.about_smul, z]⟩
  suffices ∀ (j : ℕ) E, F.Div E → N (T'.K (E + j • γ.about x)) from e ▸ this n 0 F.div_zero
  intro j
  induction j with
  | zero => exact fun E r => l (Ground.const_K m' (by simpa))
  | succ j ih =>
    intro E r
    rw [succ_nsmul, ← add_assoc]
    exact move_cell (Ground.move_mem m g) m' d q l (fun ψ => N.perm_mem g (h ψ)) (add_right_comm E .. ▸ ih _ (r.add (F.rational_base.div γ)))

theorem over_of_le {F' : C.Ground} (l : F.Le F') (c : F'.const ≤ N) (h : ∀ T ∈ F.frames, T.Over N x) (m : T ∈ F'.frames) : T.Over N x :=
  let ⟨U, u, e, _⟩ := F.exists_frame 1 Set.countable_empty
  over_of_frame (l.frames u) (e ▸ one_pos) c (h U u) m

theorem adjoin_enlarge {F' : C.Ground} (l : F.Le F') (x) : F'.adjoin x = F'.const ⊔ F.adjoin x := eq_of_forall_ge_iff fun N => by
  rw [sup_le_iff, F.adjoin_le, F'.adjoin_le]
  exact and_congr_right fun c => ⟨fun h => ⟨l.const.trans c, fun T m => h T (l.frames m)⟩, fun h _ => over_of_le l c h.2⟩

theorem mem_frames (r : F.Rational x) (m : T ∈ C.frames) (h : T.Over F.const x) : T ∈ F.frames :=
  ⟨m, over_of_le (F := F) (F' := ⟨F.const, x, F.rich, fun w => (F.wide w).imp fun T h => ⟨h.1, h.2.1, r T ⟨h.1, h.2.2⟩⟩⟩)
    ⟨le_rfl, fun T m => ⟨m.1, r T m⟩⟩ le_rfl F.rational_base ⟨m, h⟩⟩

theorem Big.le (b : Big C) (F : C.Ground) : (b.e.ground F).Le b.u.toGround :=
  have c : (b.e.ground F).const ≤ b.u.const := fun _ _ _ ⟨X, _, e⟩ => e ▸ b.const X
  ⟨c, fun _ m => mem_frames (b.rational F.base) m.1 fun ψ => c (m.2 ψ)⟩

theorem adjoin_le_overfield_const (F : C.Ground) (x) : F.adjoin x ≤ old F.const := F.adjoin_le.2 ⟨le_baseConstants_of_swaps F.rich.swaps, fun T m ψ => by
  obtain ⟨b⟩ := exists_big C
  let v : b.C'.Var := ⟨b.e.ground F, b.u.pt, b.u.generic.anti (b.le F)⟩
  obtain ⟨f, k⟩ := isVal b.u (b.e.pt x)
  rw [← F.rich.exchangeable_image_iff b.e.emb, ← b.e.K_about m.1, ← k _ (b.mem m.1)]
  exact v.rich.value_mem_overfield (f.mono (b.le F).const).extends (fun _ _ _ => id) (b.field _) (v.field_le_overfield_const (v.field_K (b.e.frame_mem m) ψ))⟩

end Maass.Values
