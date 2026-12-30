# Changelog

## [5.10.7] — 2026-12-30

### Fixed
- Upgraded the single-threaded FFmpeg.wasm core from `@ffmpeg/core@0.12.10` (FFmpeg 5.1.4) to `@ffmpeg/core@0.13.0` (FFmpeg 9.0.2), bringing a substantially newer demuxer/decoder/filter stack and broader codec support, including the `libdav1d` AV1 decoder.
- Await FFmpeg core execution results before checking the exit code or reading output, so the userscript works with both synchronous and asynchronous core execution.
- Added an `ffprobe` preflight for imported media. The journal now records the detected video codec, profile, pixel format, dimensions, frame rate, and duration; the same summary is attached to conversion errors when available.
- Kept the explicit one-thread limits as a resource bound, not as a claimed fix for every decoder error.

### Compatibility
- The FFmpeg cache is version-checked. A cached 0.12.10 core is ignored and replaced with 0.13.0 on the next conversion.
- Existing upload providers, gallery data, compression settings, and Gist synchronization formats are unchanged.

### Verification
- Full userscript source passed a JavaScript compile-only syntax check.
- Static checks confirmed the 0.13.0 core pin, awaited FFmpeg execution, FFprobe metadata extraction, and version-aware cache invalidation.
- The user's failing MP4 still needs a live browser export test; no runtime success is claimed yet.


## [5.10.6] — 2026-12-30

### Fixed
- Added explicit one-thread limits for decoding, encoding, and filter graphs as a resource bound for the single-threaded core. The user's follow-up log showed that these limits did not resolve the failing video decoder path; the broader FFmpeg core upgrade is documented in 5.10.7.
- Added a per-conversion diagnostic entry showing the exact FFmpeg arguments and the enforced thread limits.
- Removed the automatic original-file fallback introduced in 5.10.4/5.10.5. A failed export is now reported as a failed export instead of silently uploading media that does not contain the requested editor output.

### Compatibility
- No gallery data, settings, upload-provider, or Gist-sync formats were changed.
- Successful exports preserve their selected format, trim, crop, speed, loop, and compression settings.

### Verification
- Full userscript source passed a JavaScript compile-only syntax check.
- Static checks confirmed that single-thread limits apply separately to input decoding, filter graphs, and output encoding, and that failed editor exports are no longer replaced with the original file.
- A live browser export with the user's failing clip is still required to confirm runtime behavior.

## [5.10.5] — 2026-12-30

### Fixed
- Extended the original-video fallback to editor imports when only export/compression preferences were changed and MP4-to-WebP encoding fails. The source MP4 is uploaded with a visible warning that editor export preferences were not applied.
- Kept the fallback disabled when the editor changed video content through trimming, cropping, speed adjustment, or ping-pong. Such edits still fail visibly rather than silently uploading an unedited source.
- Avoided adding an "обрезка" suffix to the filename when the editor falls back to the untouched source file.

### Compatibility
- No gallery data, settings, upload-provider, or Gist-sync formats were changed.
- Standard imports and successful editor exports retain their existing behavior.

### Verification
- Full userscript source passed a JavaScript compile-only syntax check.
- Static checks confirmed that export-only editor settings can fall back to the original video, while content edits cannot.
- Live editor import and upload still require a browser-side test.

## [5.10.4] — 2026-12-30

### Fixed
- Twitch recovery checks no longer append a duplicate "gallery trigger mounted" entry when the trigger is already in its correct Chat Settings position. The entry is recorded only when the trigger is first mounted or its DOM placement changes.
- Failed automatic video-to-WebP conversion now falls back to uploading the original video, preserving the import instead of aborting it. This fallback is not used when the user requested actual media edits.
- FFmpeg diagnostics now retain recent stderr messages (excluding routine progress output) and attach them to conversion errors, making the underlying codec/filter failure visible.
- Removed duplicated FFmpeg failure detail from the displayed error message.

### Compatibility
- No gallery data, settings, upload-provider, or Gist-sync formats were changed.
- Twitch recovery behavior remains enabled; only redundant journal entries are suppressed.
- Explicitly edited media still fails visibly if its requested conversion fails; it is never silently replaced with the unedited original.

### Verification
- Full userscript source passed a JavaScript compile-only syntax check.
- Static checks confirmed that routine trigger checks do not log a mount event, video-to-WebP failures preserve the source video when safe, and FFmpeg stderr diagnostics are retained.
- Browser-side media conversion and upload still require a live import test.

## [5.10.3] — 2026-12-26

### Fixed
- Twitch gallery trigger now mounts only in the same live-chat action row as the native Chat Settings button.
- Removed the separate floating fallback placement and the approximate "first available toolbar control" placement. If Twitch has hidden or removed the Chat Settings row, the gallery trigger is removed instead of remaining visible elsewhere.
- The trigger is inserted immediately beside the native settings control, so it inherits the same row layout, collapse, visibility, and responsive behavior.
- When Twitch restores the chat action row, the existing lifecycle observer/recovery check mounts the trigger again.

### Compatibility
- No gallery data, settings, upload, conversion, or Gist-sync formats were changed.
- Kick, w.tv, and VK Video Live placement behavior is unchanged.
- Twitch layouts without a detectable Chat Settings button intentionally do not show a floating fallback.

### Verification
- Full userscript source passed a JavaScript compile-only syntax check.
- Static checks confirmed that Twitch no longer calls or defines the floating fallback and requires the native Chat Settings button before mounting.
- Live Twitch chat hide/show behavior still requires confirmation in the browser.

## [5.10.2] — 2026-12-26

### Fixed
- Fixed the Twitch gallery fallback button remaining visible over the player after the chat column is collapsed in Theatre Mode.
- The fallback button is now appended inside the detected Twitch chat subtree instead of `document.body`, so it follows the chat column's transform, clipping, and hidden state.
- The fallback uses absolute positioning against its actual offset parent and no longer forces its own visibility or opacity over the chat container's state.
- Removed the blanket Theatre Mode suppression introduced in 5.10.1: when the chat remains open in Theatre Mode, the gallery button remains available; when the chat is collapsed, the button goes away with it.

### Compatibility
- No gallery data, settings, upload, conversion, or Gist-sync formats were changed.
- Behavior on Kick, w.tv, and VK Video Live is unchanged.

### Verification
- Full userscript source passed a JavaScript compile-only syntax check.
- Static checks confirmed that the fallback is placed inside the chat region and no longer forces visibility.
- Live Twitch Theatre Mode collapse/expand behavior still requires confirmation in the browser.

## [5.10.1] — 2026-12-25

### Fixed
- The Twitch gallery trigger is now hidden while Theatre Mode is active, instead of appearing in the theater layout.
- Theatre Mode detection checks Twitch's player toggle state and known theater-layout classes.
- The trigger is restored automatically after exiting Theatre Mode. The script also rebinds its state observer when Twitch replaces the player controls during SPA navigation.

### Compatibility
- No gallery data, settings, upload, conversion, or Gist-sync formats were changed.
- The trigger's existing behavior in normal chat layout and on other supported platforms is unchanged.

### Verification
- Full userscript source passed a JavaScript compile-only syntax check.
- Live Twitch UI behavior could not be exercised in this environment and still needs confirmation in the browser.

## [5.10.0] — 2026-11-25

### Added
- Added Tubbo.lol and Olrite.lol as selectable media-upload providers alongside the existing Kappa.lol provider.
- Added a dedicated hosting selector in general settings. The selection applies only to new uploads; existing gallery links are unchanged.
- Tubbo.lol uploads use its documented `/upload` endpoint and `image` multipart field (100 MiB service limit).
- Olrite.lol uploads use its documented `/api/upload` endpoint and `file` multipart field. The script requests permanent preservation with `X-Olrite-Preserve: true`, enforces the 50 MB preserved-upload limit, and validates the documented supported formats.
- Added settings-schema migration for the new provider preference. Existing installations retain Kappa.lol as the default until the user chooses another provider.

### Compatibility
- Tubbo.lol and Olrite.lol are used only when explicitly selected. Failed uploads do not trigger automatic switching to another provider.
- The existing Kappa.lol upload path and its pre-existing Segs.lol fallback remain unchanged.
- Olrite.lol links are stored without adding a filename extension to the service URL.

### Verification
- Full userscript JavaScript syntax parsed successfully after the changes.
- Live uploads and browser playback from Tubbo.lol and Olrite.lol were not tested in this environment.

## [5.9.95] — 2026-11-07

### Fixed
- The Twitch gallery icon remains accessible when a channel timeout or ban replaces/removes the editable chat composer.
- The icon now uses the remaining chat action row when available, or a compact floating fallback inside the visible live-chat panel.
- The gallery panel now anchors to the live-chat panel when no message input exists.
- Prevented Twitch's body-level mutation observer from reinstalling itself repeatedly while the composer is unavailable.
- Bumped the userscript version to 5.9.95.

### Verification
- Full userscript JavaScript syntax check passed.
- The timeout/ban fallback placement still needs a live Twitch browser check because those restriction states cannot be simulated from the repository alone.

## [5.9.94] — 2026-11-01

### Added
- Added a refresh button to the gallery toolbar. It refreshes the local gallery view and, when GitHub Gist sync is configured, runs a sync to fetch and merge collection changes.
- Deleting media now moves the complete entry into a separate archive instead of discarding it.
- Added an archive shortcut directly below “About the app” in general settings.
- Added a gallery-style archive view with a restore control on every archived media card.
- Included archived media in JSON backups/imports and Gist synchronization. Restoring an item writes a newer update timestamp so stale remote archive copies do not undo the restore.
- Bumped the userscript version to 5.9.94 and the stored collection schema to 24.

### Verification
- Full userscript JavaScript syntax check passed.
- UI interactions, browser rendering, and cross-device Gist behavior still require a live Tampermonkey test.

## [5.9.90] — 2026-10-30

### Fixed
- The “No compression” preset no longer encodes MP4 with H.264 CRF 0 or WebM with VP8 CRF 0, which could turn a sub-megabyte cropped clip into a multi-megabyte lossless encode.
- MP4/WebM exports with this preset now retain source dimensions and frame cadence while using a bitrate budget derived from the source file's average bitrate. A small share of the budget is reserved for audio, rather than forcing 320 kbps audio.
- Updated the editor's predicted MP4/WebM output size to use the same source-bitrate budget and selected output duration.
- Updated the preset help text to explain that cropping still requires re-encoding even though resolution and FPS are retained.
- Bumped the userscript version to 5.9.90.

### Verification
- Full userscript JavaScript syntax check passed.
- MP4/WebM file sizes must still be verified with the user's sample video in the browser.

## [5.9.89] — 2026-10-30

### Fixed
- The animated WebP estimate no longer silently caps its predicted result at the original file size when edge-frame re-encoding may still exceed it.
- Video size estimates now account for the doubled duration produced by ping-pong export.
- Bumped the userscript version to 5.9.89.

### Verification
- Full userscript JavaScript syntax check passed.
- Estimated sizes remain approximate until the actual encode finishes.

## [5.9.88] — 2026-10-30

### Fixed
- Fixed the animated WebP export failure caused by debug logging reading frame counters outside their local scope.
- Replaced source-file metadata in the editor footer with a live estimate of the exported file's FPS, pixel dimensions, and file size. The estimate updates when trimming, crop geometry, speed, export format, or preset settings change.
- Animated WebP output estimates are calculated from frame timing, frame positions and compressed payload sizes, crop intersections, output scale, trim range, and optional ping-pong duplication.
- Video FPS sampling now uses presented-frame timestamps and media-time deltas from requestVideoFrameCallback instead of trying to infer FPS from timeupdate events.
- Bumped the userscript version to 5.9.88.

### Notes
- The displayed weight is a pre-encoding estimate, not a guaranteed final byte count. Re-encoded edge frames and codec behavior can change the actual size.

### Verification
- Full userscript JavaScript syntax check passed.
- Export, estimate updates, and real video FPS sampling still require browser validation with media files.

## [5.9.87] — 2026-10-30

### Fixed
- For animated WebP exports using the “No compression” preset with cropping, preserve original compressed frame payloads whenever possible and reuse them after shifting their frame offsets.
- If crop-edge frames must be re-encoded and the first full-quality result would exceed the source file size, retry at progressively lower quality only for those re-encoded frames. Unchanged in-crop frames remain byte-for-byte intact.
- Keep the requested crop even if an exceptionally compact source cannot be matched in size; report that exception instead of silently reverting to the original un-cropped file.
- Corrected debug accounting for preserved, re-encoded, and cropped-away frames.
- Bumped the userscript version to 5.9.87.

### Verification
- Full userscript JavaScript syntax check passed.
- Animated WebP crop export must still be verified against the user's actual file in a browser.

## [5.9.86] — 2026-10-30

### Fixed
- Animated WebP crop export now reuses the original compressed ANMF frame payloads whenever a frame remains fully inside the crop and no resize is needed. Only frame patches intersecting the crop boundary are decoded and re-encoded, retaining the source animation's compact delta-frame encoding instead of expanding every frame through Canvas.
- Added debug counts for preserved versus re-encoded animation frames.
- Bumped the userscript version to 5.9.86.

### Verification
- Full userscript JavaScript syntax check passed.
- Animated WebP crop size and playback still need a real browser test with the user's source file.

## [5.9.85] — 2026-10-30

### Added
- Added the original file size beside FPS and pixel dimensions in the media editor.

### Clarified
- Explained that the “No compression” export preset disables downscaling/FPS reduction and uses lossless encoding where supported; transcoding to another format can still produce a larger file.

### Verification
- Full userscript JavaScript syntax check passed.
- The displayed weight is the input file's actual byte size; output size is determined after export.

## [5.9.84] — 2026-10-30

### Added
- Added a separate preview-repeat toggle beside Play, disabled by default and independent from Ping-pong.
- Added source FPS (estimated from decoded frames during playback when supported) and pixel dimensions beside the final-duration summary.

### Fixed
- Reduced the playback stop guard so the playhead can reach the trim endpoint much more closely.
- Hid the playhead while dragging a trim boundary and prevented playback callbacks from repainting the timeline while scrubbing.
- Bumped the userscript version to 5.9.84.

### Verification
- Full userscript syntax check passed.
- Timeline behavior, FPS estimation, and repeat playback still need a real browser test in Twitch.

## [5.9.83] — 2026-10-30

### Added
- Added a mute toggle beside Play in the media editor. Video preview starts muted by default; the setting affects preview playback only and does not remove the audio track from exported video.

### Fixed
- Animated WebP files no longer go through the pinned FFmpeg.wasm decoder when the output is WebP. The browser-native frame pipeline now applies trimming, speed changes, cropping, and ping-pong while rebuilding the animated WebP container.
- Static WebP files that the browser cannot re-encode are kept as-is when the requested output is also WebP, instead of being sent to FFmpeg and failing with an unreadable input stream.
- Bumped the userscript version to 5.9.83.

### Verification
- Full userscript JavaScript syntax check passed.
- Real animated WebP export, crop, trim, and playback must still be verified in Twitch with test files.

## [5.9.82] — 2026-10-30

### Fixed
- Reverse ping-pong preview now caches frames at the video's native resolution instead of shrinking them to 240 px. The cache adapts its sampling interval to the source dimensions and is capped at 256 MiB to avoid unbounded memory use; very large sources may therefore have fewer cached reverse frames.
- Moving the crop rectangle no longer switches the selected aspect-ratio preset to “Свободно”. The preset changes to “Свободно” only when a corner handle changes the crop dimensions.
- Bumped the userscript version to 5.9.82 for Tampermonkey updates.

### Notes
- The end-of-video preview keeps a safety offset of at least 50 ms before the trim boundary so the browser can present the final decoded frame. This offset can grow with playback speed; it is not a 5 ms setting.

### Verification
- Full userscript JavaScript syntax check passed.
- Full-resolution reverse preview and crop interactions still require runtime verification in Twitch.

## [5.9.81] — 2026-10-30

### Fixed
- Fixed an editor startup failure reported after media import (`videoReverseDisplayTime is not defined`). The reverse-preview display position now lives in the editor's shared script scope, so playback and cleanup callbacks can always access it.
- Bumped the userscript version to 5.9.81 so Tampermonkey can detect the correction.

### Verification
- Full userscript JavaScript syntax check passed.
- Runtime import and playback must still be confirmed in Twitch.

All user-visible changes to the userscript are recorded here. New entries go at the top and must describe the behavior change, the affected area, and any compatibility or migration notes.

## [5.9.80] — 2026-10-30

### Fixed
- Fixed restarting video preview when playback stops at the guarded end of the selected trim range. Pressing Play now returns to the selected start instead of issuing a seek just beyond the real stopping point.
- Coalesced rapid timeline scrubbing input and serialized video seek requests. Dragging the playhead no longer floods the media element with overlapping seek operations.
- Added a bounded, downscaled frame cache for reverse ping-pong preview. Reverse playback uses cached preview frames where coverage is available, then seeks to the exact selection start before forward playback resumes. Original media and exported output quality are not reduced by this preview cache.
- Prevented stale asynchronous frame captures from being added back to the reverse cache after the cache is invalidated (for example, when playback jumps backwards).

### Editor
- Restored timecodes above the timeline, on both trim handles, and at the timeline edges.
- Changed crop dimensions from percentages to even pixel dimensions based on the source media.
- Corrected crop aspect-ratio button state. Manual crop adjustments switch the active ratio indicator to Free.
- Renamed the active crop-mode button from Done to Cancel; cancelling the crop mode restores the crop state from before entering the mode.
- Removed the stage instruction overlay.
- Replaced the old HD checkbox with a collapsible Export settings section.
- Added Default, Low, Medium, High, and No compression export presets, editable format/quality/size/FPS/bitrate/codec settings, and locally saved custom presets.

### Developer workflow
- Added a changelog policy, contribution guide, pull-request template, and an automated pull-request check requiring a changelog entry when the userscript changes.

### Verification
- JavaScript syntax check passed for the complete userscript.
- Browser-level playback, scrubbing, and export tests have not been run in a live Twitch session; please verify those workflows with a short and a longer video before relying on the release.